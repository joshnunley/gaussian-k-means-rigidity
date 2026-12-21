import JointAbsCut
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
namespace Absolute

theorem folded (q b : ℝ) :
    (∫ x, |x| * |q*x+b| - q*(phase x * phase (q*x+b)) ∂γ) = center*|b| := by
  by_cases h : q = 0
  · simp only [h,zero_mul,zero_add,sub_zero,integral_mul_const]
    exact congrArg (· * |b|) normal_abs
  refine Eq.trans ?_ (cut_integral q b h)
  apply integral_congr_ae
  filter_upwards with x
  rw [←phase_mul x,←phase_mul (q*x+b),rem]
  ring

theorem paired (q s : ℝ) :
    Signal (γ.prod γ) (fun z => z.1) (fun z => q*z.1+s*z.2) 1 (q^2+s^2) q := by
  have h := (line_signal 1 q).add (line_signal 0 s)
  simpa only [std_line,one_mul,zero_mul,one_pow,zero_pow (by decide : 2 ≠ 0),
    add_zero] using h

theorem paired_int (q s : ℝ) :
    Integrable (fun z => |z.1| * |q*z.1+s*z.2|) (γ.prod γ) := by
  have hi : Integrable (fun x : ℝ => x) γ := (normal_mgf 1).integrable
  have h₁ : Integrable (fun z : ℝ × ℝ => z.1 * (q*z.1)) (γ.prod γ) := by
    simpa only [add_zero,mul_one] using
      (raw_int q 0).mul_prod (integrable_const (μ := γ) (1:ℝ))
  have h₂ := hi.mul_prod (hi.const_mul s)
  simpa only [Pi.add_apply,←mul_add,abs_mul] using (h₁.add h₂).abs

theorem pair_abs (q s : ℝ) (hs : 0 ≤ s) (he : q^2+s^2 = 1) (hq : |q| ≤ 1) :
    (∫ z, |z.1| * |q*z.1+s*z.2| ∂γ.prod γ) = center^2*s + q*K q := by
  have h := paired q s
  rw [he] at h
  have hi := paired_int q s
  have hj := sign_prod_integrable (μ := γ.prod γ) h.first h.second
  have hc : Integrable (fun z : ℝ × ℝ =>
      |z.1| * |q*z.1+s*z.2| - q*(phase z.1 * phase (q*z.1+s*z.2))) (γ.prod γ) :=
    hi.sub (hj.const_mul _)
  have ha := integral_prod_symm _ hc
  rw [integral_sub hi (hj.const_mul _),integral_const_mul,h.signs hq] at ha
  simp_rw [folded,abs_mul,abs_of_nonneg hs] at ha
  rw [integral_const_mul,integral_const_mul,normal_abs] at ha
  linarith only [ha]

end Absolute
end Lloyd.Joint
#print axioms Lloyd.Joint.Absolute.pair_abs
