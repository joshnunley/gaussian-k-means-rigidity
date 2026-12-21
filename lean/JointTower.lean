import JointForecast
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {f g : Ω → ℝ} {u v : Λ → ℝ} {x y q x' y' q' : ℝ}

theorem Signal.tower (a : Signal μ f g x y q)
    (hx : 0 ≤ x) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    (∫ z, forecast t (s+f z) ∂μ) = forecast (x+t) s := by
  have hb := a.add (line_signal (√t) 0)
  rw [sq_sqrt ht] at hb
  have hc := hb.first_law (add_nonneg hx ht)
  have hm : Measurable (fun v : ℝ => phase (s+v)) := phase_measurable.comp (by fun_prop)
  have hi : Integrable (fun z => phase (s+(f z.1+√t*z.2))) (μ.prod (stdGaussian ℝ)) :=
    bounded_integrable (hm.comp hb.first) (by intro z; exact (abs_phase _).le)
  have he := congrArg (fun η : Measure ℝ => ∫ v, phase (s+v) ∂η) hc
  change (∫ v, phase (s+v) ∂(μ.prod (stdGaussian ℝ)).map _) =
    (∫ v, phase (s+v) ∂(stdGaussian ℝ).map _) at he
  rw [integral_map hb.first.aemeasurable hm.aestronglyMeasurable,
    integral_map (by fun_prop) hm.aestronglyMeasurable,integral_prod _ hi] at he
  simpa only [forecast,add_assoc] using he

theorem forecast_pairing (a : Signal ν u v x' y' q') (hx : 0 ≤ x') (hx' : x+x' ≤ 1)
    (hf : Measurable f) (hg : Measurable g) (t : ℝ) :
    (∫ z, forecast (1-(x+x')) (f z.1+u z.2) * forecast t (g z.1) ∂μ.prod ν) =
      ∫ z, forecast (1-x) (f z) * forecast t (g z) ∂μ := by
  have hd : Measurable (fun z : Ω × Λ => f z.1+u z.2) :=
    (hf.comp measurable_fst).add (a.first.comp measurable_snd)
  have he : Measurable (fun z : Ω × Λ => g z.1) := hg.comp measurable_fst
  rw [integral_prod _ (forecast_prod_integrable hd he _ _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_mul_const,a.tower hx (sub_nonneg.mpr hx'),
    show x'+(1-(x+x')) = 1-x by ring]

/-- Gram of two prediction increments on the same newly revealed block. -/
theorem innovation_gram (a : Signal μ f g x y q) (b : Signal ν u v x' y' q')
    (b' : Signal ν v u y' x' q') (hx : 0 ≤ x') (hy : 0 ≤ y')
    (hx' : x+x' ≤ 1) (hy' : y+y' ≤ 1) (hq : |q| ≤ 1) (hq' : |q+q'| ≤ 1) :
    (∫ z, (forecast (1-(x+x')) (f z.1+u z.2) - forecast (1-x) (f z.1)) *
      (forecast (1-(y+y')) (g z.1+v z.2) - forecast (1-y) (g z.1)) ∂μ.prod ν) =
      K (q+q') - K q := by
  have hd := a.add b
  have hf : Measurable (fun z : Ω × Λ => f z.1) := a.first.comp measurable_fst
  have hg : Measurable (fun z : Ω × Λ => g z.1) := a.second.comp measurable_fst
  have h₁ := forecast_prod_integrable (μ := μ.prod ν) hd.first hd.second (1-(x+x')) (1-(y+y'))
  have h₂ := forecast_prod_integrable (μ := μ.prod ν) hd.first hg (1-(x+x')) (1-y)
  have h₃ := forecast_prod_integrable (μ := μ.prod ν) hf hd.second (1-x) (1-(y+y'))
  have h₄ := forecast_prod_integrable (μ := μ.prod ν) hf hg (1-x) (1-y)
  have e₃ := forecast_pairing (μ := μ) b' hy hy' a.second a.first (1-x)
  simp_rw [mul_comm _ (forecast (1-x) _)] at e₃
  have e₄ : (∫ z, forecast (1-x) (f z.1) * forecast (1-y) (g z.1) ∂μ.prod ν) =
      ∫ z, forecast (1-x) (f z) * forecast (1-y) (g z) ∂μ := by
    rw [integral_prod _ h₄]
    simp
  simp_rw [sub_mul,mul_sub]
  have hsub := integral_sub (h₁.sub h₂) (h₃.sub h₄)
  simp only [Pi.sub_apply] at hsub
  rw [hsub,integral_sub h₁ h₂,integral_sub h₃ h₄,
    hd.forecast_gram hx' hy' hq',forecast_pairing b hx hx' a.first a.second,e₃,e₄,
    a.forecast_gram (by linarith) (by linarith) hq]
  ring

end Lloyd.Joint
#print axioms Lloyd.Joint.Signal.tower
#print axioms Lloyd.Joint.innovation_gram
