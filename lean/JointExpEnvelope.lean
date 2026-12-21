import JointExpTaylor
open Real Set
noncomputable section
namespace Lloyd.Joint.Trial
variable {f g h k : ℝ → ℝ} {x p B : ℝ}
variable {t : ℝ}

def envelope (x : ℝ) := exp (4*|x|)

theorem envelope_one (x : ℝ) : 1 ≤ envelope x := one_le_exp_iff.mpr (by positivity)

theorem envelope_abs (x : ℝ) : |x| ≤ envelope x := by
  unfold envelope
  linarith only [add_one_le_exp (4*|x|),abs_nonneg x]

theorem envelope_cube (x : ℝ) : envelope x^3 = exp (12*|x|) := by
  rw [envelope,←exp_nat_mul];norm_num;ring_nf

theorem scaled_envelope (ht : 0 ≤ t) (hu : t ≤ 1) (x : ℝ) (n : ℕ) (hn : n ≤ 3) :
    exp |t*x| * |t*x|^n ≤ t^n * envelope x := by
  rw [abs_mul,abs_of_nonneg ht,mul_pow,mul_left_comm, envelope]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := exp_le_exp.mpr (mul_le_of_le_one_left (abs_nonneg x) hu)
  have hp := pow_le_pow_left₀ (abs_nonneg x)
    (by linarith only [add_one_le_exp |x|] : |x| ≤ exp |x|) n
  refine (mul_le_mul he hp (by positivity) (exp_pos _).le).trans ?_
  rw [←exp_nat_mul,←exp_add,exp_le_exp]
  have h : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg x)]

theorem exp_first (ht : 0 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    |exp (t*x)-1| ≤ t*envelope x := by
  apply (exp_linear_error (t*x)).trans
  simpa only [pow_one] using scaled_envelope ht hu x 1 (by decide)

theorem exp_second (ht : 0 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    |exp (t*x)-(1+t*x)| ≤ t^2*envelope x :=
  (exp_quad_error _).trans (scaled_envelope ht hu _ 2 (by decide))

theorem exp_third (ht : 0 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    |exp (t*x)-(1+t*x+t^2/2*x^2)| ≤ t^3*envelope x := by
  rw [show t^2/2*x^2 = (t*x)^2/2 by ring]
  exact (exp_cubic_error _).trans (scaled_envelope ht hu _ 3 (by decide))

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.exp_third
