import SoftStep
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Lloyd.Soft
variable {ι : Type*} [Fintype ι]

def mask (m : ℕ) (x : ι → ℝ) := ∏ i, σ m (x i)

theorem mask_pos (m : ℕ) (x : ι → ℝ) : 0 < mask m x :=
  prod_pos fun _ _ => positive _ _

omit [Fintype ι] in
theorem partial_bound (m : ℕ) (x : ι → ℝ) (s : Finset ι) :
    ∏ i ∈ s, σ m (x i) ≤ 1 :=
  prod_le_one (fun _ _ => (positive _ _).le) (fun _ _ => bounded _ _)

theorem mask_le (m : ℕ) (x : ι → ℝ) : mask m x ≤ 1 := partial_bound m x _

theorem mask_cont (m : ℕ) : Continuous (mask m (ι:=ι)) :=
  continuous_finsetProd _ fun i _ => (cont m).comp (continuous_apply i)

theorem mask_midpoint (m : ℕ) (x y z : ι → ℝ)
    (he : ∀ i, z i = (x i+y i)/2) : mask m x * mask m y ≤ mask m z ^ 2 := by
  unfold mask
  rw [← prod_mul_distrib,← prod_pow]
  exact prod_le_prod (fun _ _ => mul_nonneg (positive _ _).le (positive _ _).le)
    (fun i _ => by rw [he]; exact midpoint _ _ _)

/-- Joint convergence away from ties. -/
theorem mask_limit {α : Type*} {L : Filter α} {m : α → ℕ}
    {x : α → ι → ℝ} {r : ι → ℝ} (hm : Tendsto m L atTop)
    (hx : ∀ i, Tendsto (fun p => x p i) L (𝓝 (r i))) (hr : ∀ i, r i ≠ 0) :
    Tendsto (fun p => mask (m p) (x p)) L
      (𝓝 (if ∀ i, 0 ≤ r i then (1:ℝ) else 0)) := by
  classical
  have hi (i : ι) : Tendsto (fun p => σ (m p) (x p i)) L (𝓝 (if 0 ≤ r i then 1 else 0)) := by
    split
    · exact to_one hm (hx i) (lt_of_le_of_ne (by assumption) (hr i).symm)
    exact to_zero hm (hx i) (lt_of_not_ge (by assumption))
  suffices he : (if ∀ i, 0 ≤ r i then (1:ℝ) else 0) = ∏ i, (if 0 ≤ r i then 1 else 0) by
    rw [he]
    exact tendsto_finsetProd _ (fun i _ => hi i)
  split
  · rename_i h
    simp [h]
  rename_i h
  obtain ⟨i,hi'⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ i) (if_neg hi')).symm

variable [DecidableEq ι]
def flux (m : ℕ) (x d : ι → ℝ) :=
  ∑ i, (∏ j ∈ univ.erase i, σ m (x j)) * (gradient m (x i) * d i)

def cost (m : ℕ) (d : ι → ℝ) := ∑ i, (m:ℝ)*|d i|

theorem flux_bound (m : ℕ) (x d : ι → ℝ) : |flux m x d| ≤ cost m d := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hp := prod_pos (s:=univ.erase i) (f:=fun j => σ m (x j)) fun _ _ => positive _ _
  rw [abs_mul,abs_of_pos hp,abs_mul]
  refine (mul_le_of_le_one_left (by positivity) (partial_bound ..)).trans ?_
  exact mul_le_mul_of_nonneg_right (gradient_bound _ _) (abs_nonneg _)

theorem flux_linear (m : ℕ) (x d e : ι → ℝ) (a b : ℝ) :
    flux m x (fun i => a*d i + b*e i) = a*flux m x d + b*flux m x e := by
  simp only [flux,Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem flux_cont (m : ℕ) (d : ι → ℝ) : Continuous (fun x => flux m x d) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_finsetProd _ fun j _ => (cont m).comp (continuous_apply j)).mul
      (((grad_cont m).comp (continuous_apply i)).mul continuous_const)

theorem mask_deriv (m : ℕ) {x : ℝ → ι → ℝ} {d : ι → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun u => x u i) (d i) t) :
    HasDerivAt (fun u => mask m (x u)) (flux m (x t) d) t := by
  have hd (i : ι) : HasDerivAt (fun u => σ m (x u i)) (gradient m (x t i)*d i) t :=
    HasDerivAt.comp (h₂ := σ m) (h := fun u => x u i) t (deriv_at m (x t i)) (hx i)
  simpa only [smul_eq_mul,mask,flux] using HasDerivAt.fun_finsetProd
    (u:=univ) (f:=fun i u => σ m (x u i)) (f':=fun i => gradient m (x t i)*d i)
    (fun i _ => hd i)

end Lloyd.Soft
#print axioms Lloyd.Soft.mask_deriv
#print axioms Lloyd.Soft.mask_limit
