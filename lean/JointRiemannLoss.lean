import JointDensity

open MeasureTheory Real
noncomputable section
namespace Lloyd.Joint
variable {x y : ℝ}

/-- The left sum controls the step squared with its right endpoint as weight. -/
theorem left_loss (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    D x * (y-x) + D 0 * y * (y-x)^2/32 ≤ potential y - potential x := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  let m := (x+y)/2
  have hm : x ≤ m := by unfold m;linarith
  have hm' : m < y := by unfold m;linarith
  have hg := D_band_growth hx hm (hm'.trans_le hy)
  have he := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hm'.le)
  have ha := lower_area hx hm (hm'.le.trans hy)
  have hb := lower_area (hx.trans hm) hm'.le hy
  unfold m at he ha hb
  linarith only [he,ha,hb,mul_nonneg (mul_nonneg D_zero_pos.le hx) (sq_nonneg (y-x))]

theorem weight_at (hx : 0 ≤ x) (hxy : x ≤ y) (hx' : x < 1) :
    weight y * D x ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (weight_anti hx hxy) (D_nonneg x)
  have hw := weight_inverse (x := x) (by rwa [abs_of_nonneg hx])
  linarith only [hw,h]

theorem right_loss_point (hx : 0 ≤ x) (hxy : x ≤ y) (hx' : x < 1) :
    D 0 + (2*weight y-D 0 * (weight y)^2) * slopeK x ≤ 2 * D x := by
  have h := mul_nonneg (sub_nonneg.mpr (D_mono le_rfl hx hx'))
    (sub_nonneg.mpr (weight_at hx hxy hx'))
  rw [←D_sq]
  linarith only [h,mul_nonneg D_zero_pos.le (sq_nonneg (1-weight y*D x))]

/-- Right endpoint quadrature also controls the squared norm missing
from the feature after multiplication by the reciprocal density. -/
theorem right_loss (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    2 * weight y * (K y-K x) + D 0 * ((y-x)-weight y ^ 2 * (K y-K x)) ≤
      2 * (potential y - potential x) := by
  have hi := slopeK_int hx hxy hy
  have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy K_cont.continuousOn
    (fun z hz => K_deriv (x := z) (by
      rw [abs_of_nonneg (hx.trans hz.1.le)]; exact hz.2.trans_le hy)) hi
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hxy
    ((intervalIntegrable_const (c := D 0)).add (hi.const_mul (2*weight y-D 0*weight y^2)))
    ((D_int hx hxy hy).const_mul 2)
    (fun _ hz => right_loss_point (hx.trans hz.1.le) hz.2.le (hz.2.trans_le hy))
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hk,← potential_sub hx hxy hy] at he
  linarith only [he]

theorem scaled_energy (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    weight y ^ 2 * (K y-K x) ≤ y-x := by
  have hi := slopeK_int hx hxy hy
  have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy K_cont.continuousOn
    (fun z hz => K_deriv (x := z) (by
      rw [abs_of_nonneg (hx.trans hz.1.le)]; exact hz.2.trans_le hy)) hi
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hxy
    (hi.const_mul (weight y ^ 2)) (intervalIntegrable_const (c := (1:ℝ))) (by
      intro z hz
      have h := weight_at (hx.trans hz.1.le) hz.2.le (hz.2.trans_le hy)
      rw [← D_sq,← mul_pow]
      exact pow_le_one₀ (mul_nonneg (weight_nn y) (D_nonneg z)) h)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,
      intervalIntegral.integral_const_mul,hk] at he
  exact he

end Lloyd.Joint
#print axioms Lloyd.Joint.left_loss
#print axioms Lloyd.Joint.right_loss
#print axioms Lloyd.Joint.scaled_energy
