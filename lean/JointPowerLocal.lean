import JointCubicTaylor
open Real Set
noncomputable section
namespace Lloyd.Joint.Trial
variable {f g h k : ℝ → ℝ} {x p B : ℝ}

theorem power_control (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : |x| ≤ 1/2) :
    |p*(p-1)*(p-2)*(1+x)^(p-3)| ≤ 16 := by
  have hx' := abs_le.mp hx
  have ht : 0 < 1+x := by linarith
  have hm : (1+x)^(p-3) ≤ 8 := by
    rcases le_total (1+x) 1 with h|h
    · have he := rpow_le_rpow_of_exponent_ge ht h (show -(3:ℝ) ≤ p-3 by linarith)
      apply he.trans
      rw [rpow_neg ht.le,show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num,rpow_natCast]
      refine (inv_anti₀ (by norm_num : 0 < (1/2:ℝ)^3) (pow_le_pow_left₀
        (by norm_num) (by linarith : (1/2:ℝ) ≤ 1+x) 3)).trans (by norm_num)
    have he := rpow_le_rpow_of_exponent_le h (show p-3 ≤ 0 by linarith)
    rw [rpow_zero] at he;linarith
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonpos (sub_nonpos.mpr hp'),
    abs_of_nonpos (show p-2 ≤ 0 by linarith),abs_of_nonneg (rpow_nonneg ht.le _)]
  have hv : p * -(p-1) ≤ 1 := mul_le_one₀ hp' (by linarith) (by linarith)
  have hu : p * -(p-1) * -(p-2) ≤ 2 :=
    (mul_le_mul hv (by linarith : -(p-2) ≤ 2) (by linarith) zero_le_one).trans_eq (one_mul _)
  exact (mul_le_mul hu hm (rpow_nonneg ht.le _) (by norm_num)).trans_eq (by norm_num)

theorem power_local (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : |x| ≤ 1/2) :
    |(1+x)^p - (1+p*x+p*(p-1)*x^2/2)| ≤ 16 * |x|^3 := by
  have hd (q t : ℝ) (ht : |t| ≤ |x|) :
      HasDerivAt (fun s : ℝ => (1+s)^q) (q*(1+t)^(q-1)) t := by
    have he : 0 < 1+t := by linarith only [(abs_le.mp (ht.trans hx)).1]
    have h := ((hasDerivAt_id' t).const_add 1).rpow_const (p := q) (Or.inl he.ne')
    rw [one_mul] at h
    exact h
  have h₂ (t : ℝ) (ht : |t| ≤ |x|) : HasDerivAt
      (fun s => p*(1+s)^(p-1)) (p*(p-1)*(1+t)^(p-2)) t := by
    rw [mul_assoc,show p-2 = p-1-1 by ring]
    exact (hd (p-1) t ht).const_mul p
  have h₃ (t : ℝ) (ht : |t| ≤ |x|) : HasDerivAt
      (fun s => p*(p-1)*(1+s)^(p-2)) (p*(p-1)*(p-2)*(1+t)^(p-3)) t := by
    rw [mul_assoc (p*(p-1)),show p-3 = p-2-1 by ring]
    exact (hd (p-2) t ht).const_mul _
  simpa only [add_zero,one_rpow,mul_one] using cubic (hd p) h₂ h₃
    (fun t ht => power_control hp hp' (ht.trans hx)) (by norm_num)

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.power_local
