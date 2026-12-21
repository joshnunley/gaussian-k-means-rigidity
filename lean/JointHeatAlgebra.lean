import JointHeatDom
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {X : Type} [TopologicalSpace X] {f g : X → ℝ → ℝ}

namespace Regular

theorem add (hf : Regular f) (hg : Regular g) :
    Regular (fun x z => f x z + g x z) := by
  refine ⟨fun z => (hf.cont z).add (hg.cont z),fun r =>
    (hf.slice r).add (hg.slice r),fun r => ?_⟩
  obtain ⟨A,B,hA,h⟩ := hf.bound r
  obtain ⟨C,D,hC,k⟩ := hg.bound r
  refine ⟨A+C,max B D,by positivity,?_⟩
  filter_upwards [h,k] with s hs ks z
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((hs z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) hA))
    ((ks z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))) hC)))

theorem mul (hf : Regular f) (hg : Regular g) :
    Regular (fun x z => f x z * g x z) := by
  refine ⟨fun z => (hf.cont z).mul (hg.cont z),fun r =>
    (hf.slice r).mul (hg.slice r),fun r => ?_⟩
  obtain ⟨A,B,hA,h⟩ := hf.bound r
  obtain ⟨C,D,hC,k⟩ := hg.bound r
  refine ⟨A*C,B+D,by positivity,?_⟩
  filter_upwards [h,k] with s hs ks z
  rw [abs_mul,add_mul,exp_add,mul_mul_mul_comm]
  exact mul_le_mul (hs z) (ks z) (abs_nonneg _) (by positivity)

theorem sum {ι : Type} {F : ι → X → ℝ → ℝ} (S : Finset ι)
    (hf : ∀ i, Regular (F i)) : Regular (fun x z => ∑ i ∈ S, F i x z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty];exact scalar continuous_const
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hf i).add ih

theorem sum_integral {ι : Type} [Fintype ι] {F : ι → X → ℝ → ℝ}
    (hf : ∀ i, Regular (F i)) (x : X) :
    (∫ z, ∑ i, F i x z ∂γ) = ∑ i, ∫ z, F i x z ∂γ :=
  integral_finsetSum _ fun i _ => (hf i).int x

end Regular
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Regular.sum
