import JointDensity

open Real MeasureTheory
noncomputable section
namespace Lloyd.Joint
variable {x y : ℝ}

theorem K_lt (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : K x < K y :=
  mul_lt_mul_of_pos_left (arcsin_lt_arcsin (by linarith) hxy hy) scaleK_pos

theorem K_diff_le (hx : 0 ≤ x) (y : ℝ) : K y - K x ≤ 1 := by
  have hl : 0 ≤ K x := mul_nonneg scaleK_pos.le (arcsin_nonneg.mpr hx)
  have hu : K y ≤ K 1 :=
    mul_le_mul_of_nonneg_left (by rw [arcsin_one];exact arcsin_le_pi_div_two _) scaleK_pos.le
  rw [K_one] at hu
  linarith

theorem cell_upper (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    potential y - potential x ≤ √(y-x) * √(K y-K x) := by
  have hi := slopeK_int hx hxy.le hy
  have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy.le K_cont.continuousOn
    (fun z hz => K_deriv (x := z) (by
      rw [abs_of_nonneg (hx.trans hz.1.le)]; exact hz.2.trans_le hy)) hi
  let a := √(y-x)
  let b := √(K y-K x)
  have ha : 0 < a := sqrt_pos_of_pos (sub_pos.mpr hxy)
  have hb : 0 < b := sqrt_pos_of_pos (sub_pos.mpr (K_lt hx hxy hy))
  have he := intervalIntegral.integral_mono_on hxy.le
    ((D_int hx hxy.le hy).const_mul (2*a*b))
    ((hi.const_mul (a^2)).add (intervalIntegrable_const (c := b^2)))
    (fun z _ => show 2*a*b * D z ≤ a^2 * slopeK z + b^2 by
      rw [← D_sq];linarith only [sq_nonneg (a*D z-b)])
  rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul,hk,← potential_sub hx hxy.le hy] at he
  have ha' : y-x = a^2 := (sq_sqrt (sub_nonneg.mpr hxy.le)).symm
  have hb' : K y-K x = b^2 := (sq_sqrt (sub_nonneg.mpr (K_lt hx hxy hy).le)).symm
  rw [ha',hb'] at he
  change potential y - potential x ≤ a*b
  apply le_of_mul_le_mul_left _ (show 0 < 2*a*b by positivity)
  linarith only [he]

theorem K_sign {s : ℝ} (hs : s*s = 1) (x : ℝ) : K (s*x) = s*K x := by
  rcases (mul_eq_zero.mp (show (s-1)*(s+1) = 0 by linarith)) with h|h
  · rw [show s = 1 by linarith,one_mul,one_mul]
  rw [show s = -1 by linarith,neg_one_mul,neg_one_mul,K_odd]

end Lloyd.Joint
#print axioms Lloyd.Joint.cell_upper
