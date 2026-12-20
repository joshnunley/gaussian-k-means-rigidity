import GaussianTransport
import SoftStep
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Topology MeasureTheory
noncomputable section
namespace Lloyd.Gauss
variable {f g h : ℝ → ℝ}

def gated (f : ℝ → ℝ) (m : ℕ) (x : ℝ) := f x * Soft.σ m x

theorem gated_bound (hf : Line f) (m : ℕ) (x : ℝ) : ‖gated f m x‖ ≤ f x := by
  have hp := hf.pos x
  rw [gated,Real.norm_of_nonneg (mul_pos hp (Soft.positive ..)).le]
  exact mul_le_of_le_one_right hp.le (Soft.bounded ..)

theorem gated_line (hf : Line f) (m : ℕ) : Line (gated f m) := by
  have hc : Continuous (gated f m) := hf.cont.mul (Soft.cont m)
  exact ⟨hc,fun x => mul_pos (hf.pos x) (Soft.positive ..),
    hf.int.mono' hc.aestronglyMeasurable (Eventually.of_forall (gated_bound hf m))⟩

theorem gated_limit (hf : Line f) : Tendsto (fun m => mass (gated f m)) atTop (𝓝 (tail f 0)) := by
  rw [tail,← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence f
    (fun m => (gated_line hf m).int.aestronglyMeasurable)
    hf.int (fun m => Eventually.of_forall (gated_bound hf m)) ?_
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  rcases lt_or_gt_of_ne hx with hn'|hp
  · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from not_lt.mpr hn'.le)]
    simpa only [gated,id_eq,mul_zero] using
      (Soft.to_zero tendsto_id tendsto_const_nhds hn').const_mul (f x)
  rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hp)]
  simpa only [gated,id_eq,mul_one] using (Soft.to_one tendsto_id tendsto_const_nhds hp).const_mul (f x)

theorem half_comparison (hf : Line f) (hg : Line g) (hh : Line h)
    (he : ∀ x y : ℝ, f x*g y ≤ h ((x+y)/2)^2) :
    tail f 0 * tail g 0 ≤ tail h 0 ^ 2 := by
  refine le_of_tendsto_of_tendsto ((gated_limit hf).mul (gated_limit hg))
    ((gated_limit hh).pow 2) (Eventually.of_forall fun m => ?_)
  refine line_comparison (gated_line hf m) (gated_line hg m) (gated_line hh m) fun x y => ?_
  unfold gated
  rw [mul_mul_mul_comm,mul_pow]
  exact mul_le_mul (he x y) (Soft.midpoint ..)
    (mul_nonneg (Soft.positive ..).le (Soft.positive ..).le) (sq_nonneg _)

end Lloyd.Gauss
#print axioms Lloyd.Gauss.half_comparison
