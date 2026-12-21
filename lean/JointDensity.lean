import JointKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Real Set Filter
noncomputable section
namespace Lloyd.Joint

def potential (x : ℝ) := ∫ z in (0:ℝ)..x, D z
def M : ℝ := potential 1

variable {x y : ℝ}

theorem D_nonneg (x : ℝ) : 0 ≤ D x := sqrt_nonneg _
theorem D_sq (x : ℝ) : D x ^ 2 = slopeK x := sq_sqrt (slopeK_nn _)
theorem D_pos (hx : |x| < 1) : 0 < D x := sqrt_pos_of_pos (slopeK_pos hx)
theorem D_zero_pos : 0 < D 0 := D_pos (by simp)
theorem D_one : D 1 = 0 := by simp [D,slopeK]

theorem D_mono (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) : D x ≤ D y := by
  apply sqrt_le_sqrt
  have hp := inner_pos (x := y) (by rwa [abs_of_nonneg (hx.trans hxy)])
  apply div_le_div_of_nonneg_left scaleK_pos.le (sqrt_pos_of_pos hp)
  exact sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx hxy 2) _)

theorem weight_anti (hx : 0 ≤ x) (hxy : x ≤ y) : weight y ≤ weight x := by
  apply sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ scaleK_pos.le
  exact sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx hxy 2) _)

theorem D_fourth (hx : |x| < 1) : D x ^ 4 * (1-x^2) = scaleK^2 := by
  have hp := inner_pos hx
  rw [show 4 = 2*2 from rfl,pow_mul,D_sq,slopeK,div_pow,sq_sqrt hp.le]
  field_simp

theorem fourth_upper (hx : 0 ≤ x) (hxy : x ≤ y) :
    y^4 - x^4 ≤ 4*y^3*(y-x) := by
  have hy := hx.trans hxy
  have hn : 0 ≤ (y-x)^2 * (x^2+2*x*y+3*y^2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith only [hn]

theorem D_band_growth (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    D 0 * y * (y-x) ≤ 4 * (D y - D x) := by
  have hn := hx.trans hxy
  have h₁ := D_fourth (x := x) (by rw [abs_of_nonneg hx];exact hxy.trans_lt hy)
  have h₂ := D_fourth (x := y) (by rwa [abs_of_nonneg hn])
  have hd := D_mono hx hxy hy
  have hp := D_pos (x := y) (by rwa [abs_of_nonneg hn])
  have hs := pow_le_pow_left₀ (D_nonneg _) hd 4
  have hq : D y ^ 4 * (y^2-x^2) ≤ D y^4 - D x^4 := by
    linarith only [h₁,h₂,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs)]
  have hb := fourth_upper (D_nonneg _) hd
  have he : D 0 * (y*(y-x)) ≤ D y * (y^2-x^2) := by
    exact mul_le_mul (D_mono le_rfl hn hy) (by nlinarith)
      (mul_nonneg hn (sub_nonneg.mpr hxy)) hp.le
  rw [mul_assoc (D 0)]
  apply he.trans
  apply le_of_mul_le_mul_left _ (show 0 < D y ^ 3 by positivity)
  linarith only [hb,hq]

theorem D_growth (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    D 0 * (y-x)^2 ≤ 4 * (D y - D x) := by
  apply le_trans _ (D_band_growth hx hxy hy)
  linarith only [mul_nonneg (mul_nonneg D_zero_pos.le hx) (sub_nonneg.mpr hxy)]

theorem slopeK_int (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    IntervalIntegrable slopeK volume x y := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg K_cont.continuousOn
  · intro z hz
    rw [min_eq_left hxy,max_eq_right hxy] at hz
    exact K_deriv (by rw [abs_of_nonneg (hx.trans hz.1.le)]; exact hz.2.trans_le hy)
  exact fun z _ => slopeK_nn z

theorem slopeK_mono (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    slopeK x ≤ slopeK y := by
  rw [← D_sq,← D_sq]
  exact pow_le_pow_left₀ (D_nonneg x) (D_mono hx hxy hy) _

theorem kernel_lower (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    slopeK x * (y-x) ≤ K y - K x := by
  have hi := slopeK_int hx hxy hy
  have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy K_cont.continuousOn
    (fun z hz => K_deriv (x := z) (by
      rw [abs_of_nonneg (hx.trans hz.1.le)]; exact hz.2.trans_le hy)) hi
  have hc := intervalIntegral.integral_mono_on_of_le_Ioo hxy
    (intervalIntegrable_const (c := slopeK x)) hi
    (fun _ hz => slopeK_mono hx hz.1.le (hz.2.trans_le hy))
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm,hk] at hc
  exact hc

theorem kernel_upper (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    K y - K x ≤ slopeK y * (y-x) := by
  have h := K_secant (show |x| ≤ y by rwa [abs_of_nonneg hx])
    (abs_of_nonneg (hx.trans hxy)).le hy
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  exact (le_abs_self _).trans h

theorem D_int (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    IntervalIntegrable D volume x y := by
  have hi := (intervalIntegrable_const (c := (1:ℝ))).add (slopeK_int hx hxy hy)
  apply hi.mono_fun'
  · have hm : Measurable D := by
      unfold D slopeK
      fun_prop
    exact hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  change ‖D z‖ ≤ 1 + slopeK z
  rw [Real.norm_eq_abs,abs_of_nonneg (D_nonneg _)]
  nlinarith only [D_sq z,sq_nonneg (D z-1),D_nonneg z]

theorem potential_sub (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    potential y - potential x = ∫ z in x..y, D z := by
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (D_int le_rfl hx (hxy.trans hy)) (D_int hx hxy hy)).symm

theorem potential_zero : potential 0 = 0 := by simp [potential]

theorem lower_area (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    D x * (y-x) ≤ potential y - potential x := by
  rw [potential_sub hx hxy hy]
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hxy
    (intervalIntegrable_const (c := D x)) (D_int hx hxy hy)
    (fun _ hz => D_mono hx hz.1.le (hz.2.trans_le hy))
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi
  exact hi

theorem area_cost (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    D x * (y-x) + D 0 * (y-x)^3/32 ≤ potential y - potential x := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  let m := (x+y)/2
  have hm : x ≤ m := by unfold m;linarith
  have hm' : m < y := by unfold m;linarith
  have hg := D_growth hx hm (hm'.trans_le hy)
  have he := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hm'.le)
  have ha := lower_area hx hm (hm'.le.trans hy)
  have hb := lower_area (hx.trans hm) hm'.le hy
  unfold m at he ha hb
  linarith only [he,ha,hb]

theorem weighted_area (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    weight y * (K y - K x) ≤ potential y - potential x := by
  have hi := slopeK_int hx hxy hy
  have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy K_cont.continuousOn
    (fun z hz => K_deriv (x := z) (by
      rw [abs_of_nonneg (hx.trans hz.1.le)]; exact hz.2.trans_le hy)) hi
  rw [potential_sub hx hxy hy,← hk,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hxy (hi.const_mul _) (D_int hx hxy hy)
  intro z hz
  have hz0 := hx.trans hz.1.le
  have hw := weight_inverse (x := z) (by rw [abs_of_nonneg hz0];exact hz.2.trans_le hy)
  have he := mul_le_mul_of_nonneg_right (weight_anti hz0 hz.2.le) (slopeK_nn z)
  refine he.trans ?_
  rw [← D_sq]
  linarith only [congrArg (fun t : ℝ => D z * t) hw]

end Lloyd.Joint
#print axioms Lloyd.Joint.area_cost
#print axioms Lloyd.Joint.weighted_area
