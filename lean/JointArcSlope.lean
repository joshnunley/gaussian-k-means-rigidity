import JointArcLevels
open MeasureTheory
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}

variable {x y z t : ℝ}

theorem slope_scale (hi : i < N) : scale N i * slopeK (level N i) ≤ 1 := by
  have he := kernel_lower (level_nn (show 0 < N by omega) i)
    (sub_pos.mp (step_pos hi)).le (level_le _ _)
  rw [scale,div_mul_eq_mul_div,div_le_iff₀ (feature_pos hi),one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (step_anti _ _) (slopeK_nn _)).trans he

theorem slope_le (hi : i < N) : slopeK (level N i) ≤ (N:ℝ)/left N i := by
  have hN : 0 < N := by omega
  have hj : 0 < left N i := zero_lt_one.trans_le (left_pos hi)
  have hx := level_nn hN i
  have hy := level_lt hi
  have hl : left N i / N ≤ √(1-level N i^2) := by
    apply le_sqrt_of_sq_le
    rw [show (left N i / (N:ℝ))^2 = 1-level N i by unfold level;ring]
    nlinarith
  have hm : scaleK ≤ 1 := by
    simpa [slopeK,K_one,K_zero] using kernel_lower (x := 0) (y := 1) le_rfl zero_le_one le_rfl
  rw [slopeK]
  have hv : scaleK / √(1-level N i^2) ≤ 1 / (left N i / N) :=
    (div_le_div_of_nonneg_left scaleK_pos.le (by positivity) hl).trans
      (div_le_div_of_nonneg_right hm (by positivity))
  rwa [one_div,inv_div] at hv

theorem feature_le (hi : i+1 < N) : feature N i ≤ 3/(N:ℝ) := by
  have hN : 0 < N := by omega
  have hv := left_pos hi
  have hj : 0 < left N (i+1) := zero_lt_one.trans_le hv
  have he := kernel_upper (level_nn hN i)
    (sub_pos.mp (step_pos (show i < N by omega))).le (level_lt hi)
  refine he.trans ((mul_le_mul_of_nonneg_right (slope_le hi) (step_nn _ _)).trans ?_)
  rw [step_eq (show i < N by omega)]
  field_simp
  linarith

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.feature_le
