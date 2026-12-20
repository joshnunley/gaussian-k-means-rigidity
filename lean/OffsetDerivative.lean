import ZoneBands
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable [DecidableEq ι]
def moveOn (S : Finset ι) (r : ι → ℝ) (t : ℝ) (k : ι) :=
  if k ∈ S then t*r k else 0

theorem move_limit (S : Finset ι) (r : ι → ℝ) (k : ι) :
    Tendsto (fun t => moveOn S r t k) (𝓝 0) (𝓝 0) := by
  unfold moveOn
  by_cases h : k ∈ S
  · simpa only [if_pos h,zero_mul,id_eq] using (tendsto_id (x:=𝓝 (0:ℝ))).mul_const (r k)
  simp only [if_neg h]
  exact tendsto_const_nhds

theorem insert_cross (A : ι → E) (i j : ι) (S : Finset ι) (r : ι → ℝ) (t s : ℝ) :
    crossSection A i j (moveOn (insert j S) r t) s = crossSection A i j (moveOn S r t) s := by
  ext y
  apply forall_congr'
  intro k
  simp only [moveOn,Finset.mem_insert,k.property.2.symm,false_or]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {A : ι → E} {i j : ι}

theorem step_probability (ha : Function.Injective A) (hij : i ≠ j)
    {S : Finset ι} (hj : j ∉ S) (r : ι → ℝ) (t : ℝ) :
    probG (zone A i (moveOn (insert j S) r t)) =
      (∫ s in -(t*r j)..0, tilted A i j (moveOn S r t) s) +
       probG (zone A i (moveOn S r t)) := by
  rw [zone_probability (ha.ne hij), zone_probability (ha.ne hij)]
  have he : tilted A i j (moveOn (insert j S) r t) = tilted A i j (moveOn S r t) := by
    funext s
    rw [tilted,tilted,insert_cross]
  rw [he,show moveOn (insert j S) r t j = t*r j by simp [moveOn],
    show moveOn S r t j = 0 by simp [moveOn,hj],neg_zero]
  exact (intervalIntegral.integral_interval_add_Ioi
    (tilted_int (ha.ne hij) _).integrableOn (tilted_int (ha.ne hij) _).integrableOn).symm

variable [Fintype ι]

theorem moved_deriv (ha : Function.Injective A) (r : ι → ℝ)
    (S : Finset ι) (hi : i ∉ S) :
    HasDerivAt (fun t => probG (zone A i (moveOn S r t)))
      (∑ j ∈ S, tie A i j 0 0*r j) 0 := by
  induction S using Finset.induction_on with
  | empty =>
    have he (t : ℝ) : moveOn ∅ r t = 0 := by ext; simp [moveOn]
    simp only [Finset.sum_empty,he]
    exact hasDerivAt_const (0:ℝ) (probG (zone A i 0))
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    have hij : i ≠ j := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
    have hS : i ∉ S := fun h => hi (Finset.mem_insert.mpr (Or.inr h))
    exact ((tilted_band ha hij (move_limit S r) (r j)).add (ih hS)).congr_of_eventuallyEq
      (Eventually.of_forall (step_probability ha hij hj r))

def laplace (A : ι → E) (z : ι → ℝ) (i : ι) :=
  ∑ j ∈ Finset.univ.erase i, tie A i j 0 0*(z i-z j)

def offsetMass (A : ι → E) (z : ι → ℝ) (i : ι) :=
  probG (zone A i (fun k => z i-z k))

theorem offset_derivative (ha : Function.Injective A) (z : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => offsetMass A (t • z) i) (laplace A z i) 0 := by
  apply (moved_deriv ha (fun j => z i - z j) (Finset.univ.erase i)
    (Finset.notMem_erase i _)).congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  unfold offsetMass
  dsimp only
  apply congrArg probG
  apply congrArg (zone A i)
  funext k
  by_cases hk : k=i
  · subst k; simp [moveOn]
  simp [moveOn,hk,mul_sub]

omit [Fintype ι] [DecidableEq ι] in
theorem offset_zero (A : ι → E) (i : ι) : offsetMass A 0 i = cellMass A i := by
  simp only [offsetMass,Pi.zero_apply,sub_zero]
  rfl

end Lloyd.Geometry
#print axioms Lloyd.Geometry.offset_derivative
