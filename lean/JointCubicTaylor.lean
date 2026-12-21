import JointKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Real Set
noncomputable section
namespace Lloyd.Joint.Trial
variable {f g h k : ℝ → ℝ} {x p B : ℝ}

theorem mvt_bound (hf : ∀ t, |t| ≤ |x| → HasDerivAt f (g t) t)
    (hg : ∀ t, |t| ≤ |x| → |g t| ≤ B) :
    |f x - f 0| ≤ B * |x| := by
  have hd (t : ℝ) (ht : t ∈ Icc (-|x|) |x|) :
      HasDerivWithinAt f (g t) (Icc (-|x|) |x|) t :=
    (hf t (abs_le.mpr ht)).hasDerivWithinAt
  have he (t : ℝ) (ht : t ∈ Icc (-|x|) |x|) : ‖g t‖ ≤ B := by
    rw [Real.norm_eq_abs];exact hg _ (abs_le.mpr ht)
  have hz : (0:ℝ) ∈ Icc (-|x|) |x| := abs_le.mp (by rw [abs_zero];exact abs_nonneg _)
  simpa only [Real.norm_eq_abs,sub_zero] using
    (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd he hz (abs_le.mp (le_refl |x|))

theorem quadratic (hf : ∀ t, |t| ≤ |x| → HasDerivAt f (g t) t)
    (hg : ∀ t, |t| ≤ |x| → HasDerivAt g (h t) t)
    (hh : ∀ t, |t| ≤ |x| → |h t| ≤ B) (hb : 0 ≤ B) :
    |f x - (f 0 + g 0*x)| ≤ B * |x|^2 := by
  have h₁ (t : ℝ) (ht : |t| ≤ |x|) :
      HasDerivAt (fun y => f y-g 0*y) (g t-g 0) t := by
    have hd := (hf t ht).sub ((hasDerivAt_id' t).const_mul (g 0))
    rw [mul_one] at hd
    exact hd
  have h₂ (t : ℝ) (ht : |t| ≤ |x|) : |g t - g 0| ≤ B * |x| :=
    (mvt_bound (fun y hy => hg y (hy.trans ht))
      (fun y hy => hh y (hy.trans ht))).trans (mul_le_mul_of_nonneg_left ht hb)
  have he := mvt_bound h₁ h₂
  rw [show f x - (f 0+g 0*x) = (f x-g 0*x)-(f 0-g 0*0) by ring, sq,←mul_assoc]
  exact he

theorem cubic (hf : ∀ t, |t| ≤ |x| → HasDerivAt f (g t) t)
    (hg : ∀ t, |t| ≤ |x| → HasDerivAt g (h t) t)
    (hh : ∀ t, |t| ≤ |x| → HasDerivAt h (k t) t)
    (hk : ∀ t, |t| ≤ |x| → |k t| ≤ B) (hb : 0 ≤ B) :
    |f x - (f 0 + g 0*x + h 0*x^2/2)| ≤ B * |x|^3 := by
  have h₁ (t : ℝ) (ht : |t| ≤ |x|) :
      HasDerivAt (fun y => f y-(g 0*y+h 0*y^2/2)) (g t - (g 0+h 0*t)) t := by
    have hi := hasDerivAt_id' t
    convert! (hf t ht).sub ((hi.const_mul (g 0)).add
      (((hi.pow 2).const_mul (h 0)).div_const 2)) using 1
    norm_num;ring
  have h₂ (t : ℝ) (ht : |t| ≤ |x|) : |g t - (g 0+h 0*t)| ≤ B * |x|^2 :=
    (quadratic (fun y hy => hg y (hy.trans ht)) (fun y hy => hh y (hy.trans ht))
      (fun y hy => hk y (hy.trans ht)) hb).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) hb)
  have he := mvt_bound h₁ h₂
  rw [show f x - (f 0+g 0*x+h 0*x^2/2) = (f x-(g 0*x+h 0*x^2/2))-
    (f 0-(g 0*0+h 0*0^2/2)) by ring, pow_succ |x| 2,←mul_assoc]
  exact he

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.cubic
