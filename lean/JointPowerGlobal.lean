import JointPowerLocal
open Real Set
noncomputable section
namespace Lloyd.Joint.Trial
variable {f g h k : ℝ → ℝ} {x p B : ℝ}

theorem power_coarse (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ 1+x) :
    |(1+x)^p - (1+p*x+p*(p-1)*x^2/2)| ≤ 2 + 2*|x| + |x|^2 := by
  have h₁ : |(1+x)^p| ≤ 1+|x| := by
    rw [abs_of_nonneg (rpow_nonneg hx p)]
    apply (rpow_le_rpow hx (add_le_add_right (le_abs_self x) 1) hp).trans
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg x) : 1 ≤ 1+|x|) hp'
  have h₂ : |p*x| ≤ |x| := by
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_of_le_one_left (abs_nonneg _) hp'
  have h₃ : |p*(p-1)*x^2/2| ≤ |x|^2 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonpos (sub_nonpos.mpr hp'),
      abs_of_nonneg (sq_nonneg _),sq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := mul_le_one₀ hp' (show 0 ≤ -(p-1) by linarith) (by linarith)
    linarith only [mul_le_of_le_one_left (sq_nonneg x) h,sq_nonneg x]
  have h₄ := abs_add_le (1:ℝ) (p*x)
  rw [abs_one] at h₄
  apply (abs_sub _ _).trans
  linarith only [h₁,h₂,h₃,h₄,abs_add_le (1+p*x) (p*(p-1)*x^2/2)]

theorem power_cubic (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ 1+x) :
    |(1+x)^p - (1+p*x+p*(p-1)*x^2/2)| ≤ 32 * |x|^3 := by
  rcases le_total |x| (1/2:ℝ) with h|h
  · exact (power_local hp hp' h).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  apply (power_coarse hp hp' hx).trans
  linarith only [h,mul_le_mul_of_nonneg_right h (abs_nonneg x),
    mul_le_mul_of_nonneg_right h (sq_nonneg |x|)]

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.power_cubic
