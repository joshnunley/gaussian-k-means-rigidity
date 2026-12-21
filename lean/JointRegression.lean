import JointScoreMGF
import JointKernelOrder
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {f g : Ω → ℝ} {u v : Λ → ℝ} {x y q x' y' q' : ℝ}
theorem std_line : stdGaussian ℝ = gaussianReal 0 1 := by
  have h := normal_projection (x := (1:ℝ)) (by simp)
  have he : (fun z : ℝ => ⟪(1:ℝ),z⟫) = id := by
    funext z; change z*1 = z;rw [mul_one]
  rwa [he,Measure.map_id] at h

theorem phase_mul (x : ℝ) : phase x * x = |x| := by
  nth_rw 2 [←phase_abs x]
  rw [←mul_assoc,phase_sq,one_mul]

theorem regression_integral (r s : ℝ) :
    (∫ z, phase z.1 * (r*z.1 + s*z.2) ∂(stdGaussian ℝ).prod (stdGaussian ℝ)) =
      center * r := by
  rw [std_line]
  let m := gaussianReal 0 1
  have hi : Integrable (fun x => x) m := (normal_mgf 1).integrable
  have hm : Integrable phase m := bounded_integrable phase_measurable (fun z => (abs_phase z).le)
  have h₁ : Integrable (fun z : ℝ × ℝ => r*|z.1|) (m.prod m) :=
    by simpa only [mul_one] using (hi.abs.const_mul r).mul_prod (integrable_const (μ := m) (1:ℝ))
  have h₂ := hm.mul_prod (hi.const_mul s)
  have he (a b : ℝ) : phase a * (r*a + s*b) = r*|a| + phase a * (s*b) := by
    nth_rw 1 [←phase_mul a];ring
  simp_rw [he]
  rw [integral_add h₁ h₂,integral_prod_mul,integral_const_mul s,integral_id_gaussianReal,
    mul_zero,mul_zero,add_zero,integral_prod _ h₁]
  simp [m,integral_const_mul,normal_abs,mul_comm]

theorem Signal.regression (a : Signal μ f g 1 y q) (h : q^2 ≤ y) :
    (∫ z, phase (f z) * g z ∂μ) = center * q := by
  have hs : Signal ((stdGaussian ℝ).prod (stdGaussian ℝ))
      (fun z => z.1) (fun z => q*z.1 + √(y-q^2)*z.2) 1 y q := by
    have hb := (line_signal 1 q).add (line_signal 0 (√(y-q^2)))
    simpa only [one_mul,zero_mul,one_pow,zero_pow (by decide : 2 ≠ 0),
      add_zero,sq_sqrt (sub_nonneg.mpr h),add_sub_cancel] using hb
  exact (a.transfer hs (fun z => phase z.1*z.2)
    ((phase_measurable.comp measurable_fst).mul measurable_snd)).trans (regression_integral _ _)

end Lloyd.Joint
#print axioms Lloyd.Joint.Signal.regression
