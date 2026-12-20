import OffsetGrid
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


def energy (A : ι → E) (z : ι → ℝ) := ∑ i, laplace A z i * z i
def gridCount (n : ℕ) := ∑ i ∈ Finset.range n, (i:ℝ)

theorem gridCount_eq (n : ℕ) : gridCount n = n*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp [gridCount]
  | succ n ih =>
    rw [gridCount,Finset.sum_range_succ,← gridCount,ih,Nat.cast_succ]
    ring

theorem energy_scale (A : ι → E) (z : ι → ℝ) (a : ℝ) : energy A (a • z) = a^2 * energy A z := by
  rw [energy,energy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [laplace,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem linear_deriv (ha : Function.Injective A) (z v : ι → ℝ) (k : ℝ) :
    HasDerivAt (fun t => linearBid A z (k*t) v)
      (k * ∑ i, laplace A z i * v i) 0 := by
  rw [Finset.mul_sum]
  unfold linearBid
  apply HasDerivAt.fun_sum
  intro i _
  have h : HasDerivAt (fun u : ℝ => offsetMass A (u • z) i) (laplace A z i) (k*0) := by
    rw [mul_zero]; exact offset_derivative ha z i
  have hp := (HasDerivAt.comp (h₂:=fun u : ℝ => offsetMass A (u • z) i)
    (h:=fun t : ℝ => k*t) 0 h ((hasDerivAt_id' _).const_mul k)).mul_const (v i)
  rw [mul_one,mul_comm _ k,mul_assoc] at hp
  exact hp

theorem bids_deriv (ha : Function.Injective A) (z : ι → ℝ) (n : ℕ) :
    HasDerivAt (bids A z n) (gridCount n * energy A z) 0 := by
  rw [gridCount,Finset.sum_mul]
  exact HasDerivAt.fun_sum fun k _ => linear_deriv ha z z k

variable [Nonempty ι]

theorem clipped_limit (ha : Function.Injective A) (z q : ι → ℝ) (n : ℕ) :
    Tendsto (fun t => min (excess A z q n t) (gridCount n*energy A z)) (𝓝[≠] 0)
      (𝓝 (gridCount n*energy A z)) := by
  have h₁ := (bids_deriv ha z n).tendsto_slope
  have h₂ : Tendsto (fun t : ℝ => linearBid A z (n*t) q) (𝓝[≠] 0) (𝓝 (meanBid A q)) := by
    have h := (linear_deriv ha z q n).continuousAt.tendsto
    rw [mul_zero,linear_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hl := h₁.add ((h₂.sub_const (meanBid A q)).const_mul ((n:ℝ)^2))
  rw [sub_self,mul_zero,add_zero] at hl
  have hh := hl.min (tendsto_const_nhds (x:=gridCount n*energy A z))
  rw [min_self] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact min_le_min (excess_lower ha z q n ht) le_rfl
  exact Eventually.of_forall fun t => min_le_right _ _

end Lloyd.Geometry
#print axioms Lloyd.Geometry.clipped_limit
