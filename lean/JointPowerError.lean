import JointPowerGlobal
open Real Set
noncomputable section
namespace Lloyd.Joint.Trial
variable {f g h k : ℝ → ℝ} {x p B : ℝ}

def jet (p t a b : ℝ) :=
  1 + p*t*a + (p*b + p*(p-1)*a^2)*t^2/2

theorem jet_bound {t a b M : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hM : 1 ≤ M) (ha : |a| ≤ M) (h0 : 0 ≤ 1+x) (h1 : |x| ≤ t*M)
    (h2 : |x-t*a| ≤ t^2*M) (h3 : |x-(t*a+t^2/2*b)| ≤ t^3*M) :
    |(1+x)^p - jet p t a b| ≤ 34 * t^3 * M^3 := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hm₂ : M ≤ M^2 := by nlinarith
  have hm₃ : M^2 ≤ M^3 := by nlinarith only [mul_le_mul_of_nonneg_left hM (sq_nonneg M)]
  have he := power_cubic hp hp' h0
  have hc := he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) h1 3) (by norm_num))
  have h₄ : |x + t*a| ≤ 2*t*M := by
    have h := abs_add_le x (t*a)
    rw [abs_mul,abs_of_nonneg ht] at h
    linarith only [h,h1,mul_le_mul_of_nonneg_left ha ht]
  have hs : |x^2-(t*a)^2| ≤ 2*t^3*M^3 := by
    rw [sq_sub_sq,abs_mul]
    apply (mul_le_mul h₄ h2 (abs_nonneg _) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_left hm₃ (pow_nonneg ht 3)]
  have h₅ : |p*(x-(t*a+t^2/2*b))| ≤ t^3*M^3 := by
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp').trans
      (h3.trans (mul_le_mul_of_nonneg_left (hm₂.trans hm₃) (pow_nonneg ht 3)))
  have h₆ : |p*(p-1)*(x^2-(t*a)^2)| ≤ 2*t^3*M^3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonpos (sub_nonpos.mpr hp')]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ hp' (by linarith) (by linarith))).trans hs
  unfold jet
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  obtain ⟨hl',hu'⟩ := abs_le.mp h₅
  obtain ⟨hl'',hu''⟩ := abs_le.mp h₆
  exact abs_le.mpr ⟨by linarith only [hl,hl',hl''],by linarith only [hu,hu',hu'']⟩

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.jet_bound
