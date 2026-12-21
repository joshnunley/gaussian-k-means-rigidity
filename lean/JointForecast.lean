import JointSignalLaw
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {f g : Ω → ℝ} {u v : Λ → ℝ} {x y q x' y' q' : ℝ}

/-- Prediction of the ultimate sign from a partial sum v and
remaining variance t. At variance zero this is the sign itself. -/
def forecast (t v : ℝ) := ∫ z, phase (v+√t*z) ∂stdGaussian ℝ

theorem forecast_zero (v : ℝ) : forecast 0 v = phase v := by simp [forecast]

theorem forecast_measurable (t : ℝ) : Measurable (forecast t) := by
  have h : Measurable (fun z : ℝ × ℝ => phase (z.1+√t*z.2)) :=
    phase_measurable.comp (by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem forecast_bound (t v : ℝ) : |forecast t v| ≤ 1 := by
  unfold forecast
  rw [←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (by simp [Real.norm_eq_abs,abs_phase])

theorem bounded_integrable {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
    Integrable f μ := by
  apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
  filter_upwards with z
  exact (Real.norm_eq_abs _).le.trans (hb z)

theorem sign_prod_integrable (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun z => phase (f z) * phase (g z)) μ := by
  apply bounded_integrable ((phase_measurable.comp hf).mul (phase_measurable.comp hg))
  intro z
  simp only [Pi.mul_apply,Function.comp_apply,abs_mul,abs_phase,mul_one,le_refl]

theorem forecast_prod_integrable (hf : Measurable f) (hg : Measurable g) (a b : ℝ) :
    Integrable (fun z => forecast a (f z) * forecast b (g z)) μ := by
  apply bounded_integrable (((forecast_measurable a).comp hf).mul
    ((forecast_measurable b).comp hg))
  intro z
  simp only [Pi.mul_apply,Function.comp_apply,abs_mul]
  exact mul_le_one₀ (forecast_bound _ _) (abs_nonneg _) (forecast_bound _ _)

theorem completion_signal (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Signal ((stdGaussian ℝ).prod (stdGaussian ℝ))
      (fun z => √x*z.1) (fun z => √y*z.2) x y 0 := by
  have h := (line_signal (√x) 0).add (line_signal 0 (√y))
  simpa only [sq_sqrt hx,sq_sqrt hy,zero_pow (by decide : 2 ≠ 0),
    zero_mul,mul_zero,zero_add,add_zero] using h

/-- Two independent completions leave only the covariance of the
shared part. This includes singular endpoints and negative q. -/
theorem Signal.forecast_gram (a : Signal μ f g x y q)
    (hx : x ≤ 1) (hy : y ≤ 1) (hq : |q| ≤ 1) :
    (∫ z, forecast (1-x) (f z) * forecast (1-y) (g z) ∂μ) = K q := by
  have h := a.add (completion_signal _ _ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
  rw [add_sub_cancel,add_sub_cancel,add_zero] at h
  have he := h.signs hq
  rw [integral_prod _ (sign_prod_integrable h.first h.second)] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with z
  unfold forecast
  rw [←integral_prod_mul]

end Lloyd.Joint
#print axioms Lloyd.Joint.Signal.forecast_gram
