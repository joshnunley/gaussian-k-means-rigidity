import JointInitialJump
open Real Finset Matrix
noncomputable section
namespace Lloyd.Joint

/-- The inverse of K on sign correlations. -/
def back (s : ℝ) := sin (π/2*s)
/-- The conjugate of chi as a function of the sign correlation. -/
def psi (s : ℝ) := scaleK*(1-cos (π/2*s))

theorem scaleK_half : scaleK*(π/2) = 1 := by unfold scaleK; field_simp

theorem back_K {q : ℝ} (hq : |q| ≤ 1) : back (K q) = q := by
  have h := abs_le.mp hq
  have he : π/2*K q = arcsin q := by
    unfold K; rw [←mul_assoc,mul_comm (π/2),scaleK_half,one_mul]
  rw [back,he,sin_arcsin h.1 h.2]

theorem K_back {s : ℝ} (hs : |s| ≤ 1) : K (back s) = s := by
  have h := abs_le.mp hs
  have hp := pi_pos
  rw [K,back,arcsin_sin (by nlinarith) (by nlinarith),←mul_assoc,scaleK_half,one_mul]

theorem back_bound (s : ℝ) : |back s| ≤ 1 := abs_sin_le_one _

theorem psi_nn (s : ℝ) : 0 ≤ psi s :=
  mul_nonneg scaleK_pos.le (sub_nonneg.mpr (cos_le_one _))

theorem psi_zero : psi 0 = 0 := by simp [psi]

theorem psi_K (q : ℝ) : chi q = q*K q - psi (K q) := by
  have he : π/2*K q = arcsin q := by
    unfold K; rw [←mul_assoc,mul_comm (π/2),scaleK_half,one_mul]
  rw [psi,he,cos_arcsin,chi]
  ring

theorem back_deriv (s : ℝ) : HasDerivAt back (π/2*cos (π/2*s)) s := by
  have h := ((hasDerivAt_id' s).const_mul (π/2)).sin
  rw [mul_one,mul_comm] at h
  exact h

theorem psi_deriv (s : ℝ) : HasDerivAt psi (back s) s := by
  have h := ((((hasDerivAt_id' s).const_mul (π/2)).cos).const_sub 1).const_mul scaleK
  convert! h using 1
  rw [mul_one,back]
  linear_combination -(sin (π/2*s))*scaleK_half

theorem back_cont : Continuous back := by unfold back; fun_prop
theorem psi_cont : Continuous psi := by unfold psi; fun_prop

theorem curvature {s : ℝ} (hs : |s| ≤ 1) (k z : ℝ) :
    z^2/(k*slopeK (back s)) = z^2/k*(π/2*cos (π/2*s)) := by
  have h := abs_le.mp hs
  have hp := pi_pos
  have hc : 0 ≤ cos (π/2*s) := cos_nonneg_of_mem_Icc ⟨by nlinarith,by nlinarith⟩
  have he : √(1-back s^2) = cos (π/2*s) := by
    rw [back,←cos_sq',sqrt_sq hc]
  rw [Trial.Quad.recip_slope,he]
  have hk : z^2/(k*scaleK) = z^2/k*(π/2) := by
    rw [div_mul_eq_div_div,div_eq_iff scaleK_pos.ne']
    linear_combination -(z^2/k)*scaleK_half
  rw [hk];ring

theorem K_strict {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ (y-x)*(K y-K x) ∧ ((y-x)*(K y-K x) = 0 → x = y) := by
  constructor
  · rcases le_total x y with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (K_monotone h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (K_monotone h))
  intro h
  rcases mul_eq_zero.mp h with h|h
  · linarith
  rw [←back_K hx,←back_K hy,sub_eq_zero.mp h]

end Lloyd.Joint
#print axioms Lloyd.Joint.curvature
