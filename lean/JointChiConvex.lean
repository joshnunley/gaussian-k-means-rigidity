import JointChi
open Real Set MeasureTheory
noncomputable section
namespace Lloyd.Joint
variable {x y : ℝ}

theorem chi_cont : Continuous chi := by
  unfold chi
  exact (continuous_const.mul (((continuous_const.sub
    (continuous_id'.pow 2)).sqrt).sub continuous_const)).add (continuous_id'.mul K_cont)

theorem chi_zero : chi 0 = 0 := by simp [chi]

theorem chi_deriv (hx : |x| < 1) : HasDerivAt chi (K x) x := by
  have hp := inner_pos hx
  have h := hasDerivAt_id' x
  have hr := (((h.pow 2).const_sub 1).sqrt hp.ne').sub_const 1
  convert! (hr.const_mul scaleK).add (h.mul (K_deriv hx)) using 1
  simp only [slopeK,Pi.pow_apply,one_mul,mul_one]
  have hs := sqrt_pos_of_pos hp
  field_simp
  ring

theorem K_monotone : Monotone K :=
  fun _ _ h => mul_le_mul_of_nonneg_left (arcsin_le_arcsin h) scaleK_pos.le

theorem chi_secants (hx : -1 ≤ x) (he : x ≤ y) (hy : y ≤ 1) :
    K x * (y-x) ≤ chi y - chi x ∧ chi y - chi x ≤ K y * (y-x) := by
  have hi : IntervalIntegrable K volume x y := K_cont.intervalIntegrable x y
  have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he chi_cont.continuousOn
    (fun z hz => chi_deriv (abs_lt.mpr ⟨hx.trans_lt hz.1,hz.2.trans_le hy⟩)) hi
  have ha := intervalIntegral.integral_mono_on he (intervalIntegrable_const (c := K x))
    hi (fun _ hz => K_monotone hz.1)
  have hb := intervalIntegral.integral_mono_on he hi (intervalIntegrable_const (c := K y))
    (fun _ hz => K_monotone hz.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm,hk] at ha
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm,hk] at hb
  exact ⟨ha,hb⟩

/-- The tangent bound holds for both signs and at the two endpoints. -/
theorem chi_support (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    chi x + K x * (y-x) ≤ chi y := by
  rcases le_total x y with h|h
  · linarith only [(chi_secants (abs_le.mp hx).1 h (abs_le.mp hy).2).1]
  linarith only [(chi_secants (abs_le.mp hy).1 h (abs_le.mp hx).2).2]

theorem K_bound (hx : |x| ≤ 1) : |K x| ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  exact abs_le.mpr ⟨by simpa only [K_odd,K_one] using K_monotone hl,
    (K_monotone hu).trans_eq K_one⟩

theorem chi_lip (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |chi y - chi x| ≤ |y-x| := by
  have h (z : ℝ) (hz : |z| ≤ 1) : K z * (y-x) ≤ |y-x| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (K_bound hz)
  have hh : -(K x * (y-x)) ≤ |y-x| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (K_bound hx)
  exact abs_le.mpr ⟨by linarith only [chi_support hx hy,hh],
    by linarith only [chi_support hy hx,h y hy]⟩

end Lloyd.Joint
#print axioms Lloyd.Joint.chi_support
#print axioms Lloyd.Joint.chi_lip
