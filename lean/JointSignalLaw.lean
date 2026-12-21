import JointSignal
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {f g : Ω → ℝ} {u v : Λ → ℝ} {x y q x' y' q' : ℝ}

theorem line_signal (a b : ℝ) : Signal (stdGaussian ℝ)
    (fun z => a*z) (fun z => b*z) (a^2) (b^2) (a*b) := by
  have h (x y : ℝ) : ⟪x,y⟫ = x*y := by change y*x = _;ring
  simpa only [h,Real.norm_eq_abs,sq_abs] using signal_proj a b

theorem Signal.signs (a : Signal μ f g 1 1 q) (hq : |q| ≤ 1) :
    (∫ z, phase (f z) * phase (g z) ∂μ) = K q := by
  let u := ray 0
  let v := ray (arccos q)
  have hu : ‖u‖ = 1 := ray_norm _
  have hv : ‖v‖ = 1 := ray_norm _
  have he : ⟪u,v⟫ = q := by
    unfold u v
    rw [ray_pair,zero_sub,cos_neg,cos_arccos (abs_le.mp hq).1 (abs_le.mp hq).2]
  have b := signal_proj u v
  rw [hu,hv,one_pow,he] at b
  have hm : Measurable (fun z : ℝ × ℝ => phase z.1 * phase z.2) :=
    (phase_measurable.comp measurable_fst).mul (phase_measurable.comp measurable_snd)
  exact (a.transfer b _ hm).trans ((gaussian_sign_kernel hu hv).trans (congrArg K he))

theorem Signal.first_law (a : Signal μ f g x y q) (hx : 0 ≤ x) :
    μ.map f = (stdGaussian ℝ).map (fun z => √x*z) := by
  have b := line_signal (√x) 0
  rw [sq_sqrt hx] at b
  have eq (t : ℝ) (L : StrongDual ℝ ℝ) :
      varianceForm x t q (L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) =
        varianceForm x (0^2) (√x*0) (L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
    simp [varianceForm]
  apply Measure.ext_of_charFunDual
  funext L
  have ha := a.integral_cf (L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hb := b.integral_cf (L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  rw [eq] at ha
  rw [charFunDual_apply,charFunDual_apply,integral_map a.first.aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  exact ha.trans hb.symm

end Lloyd.Joint
#print axioms Lloyd.Joint.Signal.signs
#print axioms Lloyd.Joint.Signal.first_law
