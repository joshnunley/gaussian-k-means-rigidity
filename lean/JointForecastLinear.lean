import JointRegression
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {f g : Ω → ℝ} {u v : Λ → ℝ} {x y q x' y' q' : ℝ}
theorem Signal.predict_linear (a : Signal μ f g x y q) (hx : x ≤ 1) (hq : q^2 ≤ y)
    (hg : Integrable g μ) :
    (∫ z, forecast (1-x) (f z) * g z ∂μ) = center * q := by
  have h := a.add (line_signal (√(1-x)) 0)
  simp only [sq_sqrt (sub_nonneg.mpr hx),mul_zero,zero_mul,add_zero,add_sub_cancel,
    zero_pow (by decide : 2 ≠ 0)] at h
  have he := h.regression hq
  have h₁ : Integrable (fun z : Ω × ℝ => |g z.1|) (μ.prod (stdGaussian ℝ)) := by
    simpa only [mul_one] using hg.abs.mul_prod (integrable_const (μ := stdGaussian ℝ) (1:ℝ))
  have hi : Integrable (fun z => phase (f z.1+√(1-x)*z.2)*g z.1) (μ.prod (stdGaussian ℝ)) := by
    apply h₁.mono' ((phase_measurable.comp h.first).mul h.second).aestronglyMeasurable
    filter_upwards with z
    simp only [Pi.mul_apply,Function.comp_apply,Real.norm_eq_abs,abs_mul,abs_phase,one_mul,le_refl]
  rw [integral_prod _ hi] at he
  simpa only [integral_mul_const,forecast] using he

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem projection_gram (v w : E) : (∫ z, ⟪v,z⟫ * ⟪w,z⟫ ∂stdGaussian E) = ⟪v,w⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id v w
  rw [covarianceBilin_stdGaussian,innerSL_apply_apply] at h
  simpa only [id_eq,integral_id_stdGaussian,sub_zero] using h.symm

theorem projection_integrable (v w : E) :
    Integrable (fun z => ⟪v,z⟫ * ⟪w,z⟫) (stdGaussian E) := by
  have h (u : E) : MemLp (fun z => ⟪u,z⟫) 2 (stdGaussian E) := by
    simpa only [ENNReal.coe_ofNat] using (proj_mgf u).memLp 2
  exact (h v).integrable_mul (h w)

theorem forecast_cross_int (a b : E) (t : ℝ) :
    Integrable (fun z => forecast t ⟪a,z⟫ * ⟪b,z⟫) (stdGaussian E) := by
  have h := (forecast_measurable t).comp (innerSL ℝ a).measurable
  apply (proj_mgf b).integrable.abs.mono' (h.mul (innerSL ℝ b).measurable).aestronglyMeasurable
  filter_upwards with z
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (forecast_bound t _)

end Lloyd.Joint
#print axioms Lloyd.Joint.Signal.predict_linear
#print axioms Lloyd.Joint.projection_gram
