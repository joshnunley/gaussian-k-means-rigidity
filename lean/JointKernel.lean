import JointVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Real Set
noncomputable section
namespace Lloyd.Joint

def scaleK : ℝ := 2 / π
def K (x : ℝ) := scaleK * arcsin x
def slopeK (x : ℝ) := scaleK / √(1-x^2)
def D (x : ℝ) := √(slopeK x)
/-- Value zero at 1 is intentional. -/
def weight (x : ℝ) := √(√(1-x^2) / scaleK)
def ratio (x u b : ℝ) : ℝ :=
  if b = 1 then 1 else weight x * weight u * slopeK b

variable {x u y z b : ℝ}

theorem scaleK_pos : 0 < scaleK := by unfold scaleK; positivity
theorem K_zero : K 0 = 0 := by simp [K]
theorem K_one : K 1 = 1 := by
  rw [K,arcsin_one,scaleK]
  field_simp
theorem K_odd (x : ℝ) : K (-x) = -K x := by simp [K, arcsin_neg]
theorem K_cont : Continuous K := continuous_const.mul continuous_arcsin
theorem slopeK_nn (x : ℝ) : 0 ≤ slopeK x := div_nonneg scaleK_pos.le (sqrt_nonneg _)
theorem weight_nn (x : ℝ) : 0 ≤ weight x := sqrt_nonneg _
theorem weight_one : weight 1 = 0 := by simp [weight]
theorem weight_sq (x : ℝ) : weight x ^ 2 = √(1-x^2) / scaleK :=
  sq_sqrt (div_nonneg (sqrt_nonneg _) scaleK_pos.le)

theorem inner_pos (hx : |x| < 1) : 0 < 1-x^2 := by
  have h := abs_lt.mp hx
  nlinarith

theorem slopeK_pos (hx : |x| < 1) : 0 < slopeK x :=
  div_pos scaleK_pos (sqrt_pos_of_pos (inner_pos hx))

theorem weight_inverse (hx : |x| < 1) : D x * weight x = 1 := by
  have hp := sqrt_pos_of_pos (inner_pos hx)
  have hs := scaleK_pos
  rw [D,weight,← Real.sqrt_mul (slopeK_nn _),slopeK]
  field_simp
  simp

theorem K_deriv (hx : |x| < 1) : HasDerivAt K (slopeK x) x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  unfold K
  simpa only [slopeK,← mul_div_assoc,mul_one] using
    (hasDerivAt_arcsin hl.ne' hu.ne).const_mul scaleK

theorem K_secant (hy : |y| ≤ b) (hz : |z| ≤ b) (hb : b < 1) :
    |K z - K y| ≤ slopeK b * |z-y| := by
  have ha : |b| < 1 := by rw [abs_of_nonneg ((abs_nonneg _).trans hy)];exact hb
  have hd (v : ℝ) (hv : v ∈ Icc (-b) b) : HasDerivWithinAt K (slopeK v) (Icc (-b) b) v :=
    (K_deriv ((abs_le.mpr hv).trans_lt hb)).hasDerivWithinAt
  have he (v : ℝ) (hv : v ∈ Icc (-b) b) : ‖slopeK v‖ ≤ slopeK b := by
    rw [Real.norm_eq_abs,abs_of_nonneg (slopeK_nn _)]
    apply div_le_div_of_nonneg_left scaleK_pos.le (sqrt_pos_of_pos (inner_pos ha))
    have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hv) 2
    rw [sq_abs] at hs
    exact sqrt_le_sqrt (sub_le_sub_left hs _)
  simpa only [Real.norm_eq_abs] using (convex_Icc (-b) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd he (abs_le.mp hy) (abs_le.mp hz)

theorem weight_fourth (hx : |x| ≤ 1) : weight x ^ 4 = (1-x^2) / scaleK^2 := by
  have he := abs_le.mp hx
  rw [show 4 = 2*2 from rfl,pow_mul,weight_sq,div_pow,sq_sqrt (by nlinarith)]

theorem ratio_law (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hp : b^2 ≤ x*u) : SlopeRatio x u b (ratio x u b) := by
  have he : b = 1 → x = 1 := by
    intro h
    rw [h] at hp
    nlinarith
  by_cases h : b = 1
  · simp [SlopeRatio,ratio,h,he h]
  rw [ratio,if_neg h]
  refine ⟨mul_nonneg (mul_nonneg (weight_nn _) (weight_nn _)) (slopeK_nn _),
    fun h' => (h h').elim,?_⟩
  have hpos : 0 < 1-b^2 := inner_pos (by rw [abs_of_nonneg hb];exact lt_of_le_of_ne hb' h)
  rw [mul_pow,mul_pow,weight_fourth (by rwa [abs_of_nonneg hx]),
    weight_fourth (by rwa [abs_of_nonneg hu]),slopeK,div_pow,
    show (√(1-b^2))^4 = (1-b^2)^2 by rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt hpos.le]]
  have hs := scaleK_pos
  field_simp

theorem scaled_secant (hx : 0 ≤ x) (hx' : x ≤ 1) (hu' : u ≤ 1)
    (hy : |y| ≤ b) (hz : |z| ≤ b) (hb : b ≤ 1) (hp : b^2 ≤ x*u) :
    |weight x * weight u * (K z - K y)| ≤ ratio x u b * |z-y| := by
  by_cases h : b = 1
  · rw [h] at hp
    have he : x = 1 := by nlinarith
    rw [he,weight_one,zero_mul,zero_mul,abs_zero,ratio,if_pos h,one_mul]
    exact abs_nonneg _
  have hw := mul_nonneg (weight_nn x) (weight_nn u)
  rw [abs_mul,abs_of_nonneg hw,ratio,if_neg h,mul_assoc (weight x * weight u)]
  exact mul_le_mul_of_nonneg_left (K_secant hy hz (lt_of_le_of_ne hb h)) hw

end Lloyd.Joint
#print axioms Lloyd.Joint.ratio_law
#print axioms Lloyd.Joint.scaled_secant
