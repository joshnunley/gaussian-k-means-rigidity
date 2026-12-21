import JointCubicTaylor
open Real Set
noncomputable section
namespace Lloyd.Joint.Trial
variable {f g h k : ℝ → ℝ} {x p B : ℝ}

theorem exp_derivative_bound (t : ℝ) (ht : |t| ≤ |x|) : |exp t| ≤ exp |x| := by
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans ht)

theorem exp_linear_error (x : ℝ) : |exp x-1| ≤ exp |x| * |x| := by
  simpa only [exp_zero] using
    mvt_bound (fun t _ => hasDerivAt_exp t) (exp_derivative_bound (x := x))

theorem exp_quad_error (x : ℝ) : |exp x-(1+x)| ≤ exp |x| * |x|^2 := by
  simpa only [exp_zero,one_mul] using
    quadratic (fun t _ => hasDerivAt_exp t) (fun t _ => hasDerivAt_exp t)
      (exp_derivative_bound (x := x)) (exp_pos _).le

theorem exp_cubic_error (x : ℝ) : |exp x-(1+x+x^2/2)| ≤ exp |x| * |x|^3 := by
  simpa only [exp_zero,one_mul] using
    cubic (fun t _ => hasDerivAt_exp t) (fun t _ => hasDerivAt_exp t)
      (fun t _ => hasDerivAt_exp t) (exp_derivative_bound (x := x)) (exp_pos _).le

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.exp_cubic_error
