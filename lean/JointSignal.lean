import JointPolarLaw
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {f g : Ω → ℝ} {u v : Λ → ℝ} {x y q x' y' q' : ℝ}

def cf (x : ℝ) := Complex.exp (-(x : ℂ)/2)

def varianceForm (x y q : ℝ) (L : StrongDual ℝ (ℝ × ℝ)) :=
  (L (1,0))^2 * x + (L (0,1))^2 * y + 2 * L (1,0) * L (0,1) * q

/-- Centered joint Gaussian law specified by its three second moments. -/
structure Signal (μ : Measure Ω) (f g : Ω → ℝ) (x y q : ℝ) : Prop where
  first : Measurable f
  second : Measurable g
  law : ∀ L : StrongDual ℝ (ℝ × ℝ), charFunDual (μ.map (fun z => (f z,g z))) L =
    cf (varianceForm x y q L)

theorem cf_add (x y : ℝ) : cf (x+y) = cf x * cf y := by
  unfold cf
  rw [←Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

theorem signal_proj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a b : E) :
    Signal (stdGaussian E) (fun z => ⟪a,z⟫) (fun z => ⟪b,z⟫) (‖a‖^2) (‖b‖^2) ⟪a,b⟫ := by
  refine ⟨(innerSL ℝ a).measurable,(innerSL ℝ b).measurable,fun L => ?_⟩
  change charFunDual ((stdGaussian E).map (pairProj a b)) L = _
  rw [charFunDual_map,charFunDual_stdGaussian,pairProj_norm,← Complex.ofReal_pow]
  have h : ‖L (1,0) • a + L (0,1) • b‖^2 = varianceForm (‖a‖^2) (‖b‖^2) ⟪a,b⟫ L := by
    rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,varianceForm]
    ring
  rw [h]; rfl

namespace Signal
variable (a : Signal μ f g x y q)
include a

omit [IsProbabilityMeasure μ] in
theorem integral_cf (L : StrongDual ℝ (ℝ × ℝ)) :
    (∫ z, Complex.exp ((L (f z,g z) : ℂ)*Complex.I) ∂μ) = cf (varianceForm x y q L) := by
  have h := a.law L
  rwa [charFunDual_apply,integral_map (a.first.prodMk a.second).aemeasurable
    (by fun_prop)] at h

theorem add (b : Signal ν u v x' y' q') :
    Signal (μ.prod ν) (fun z => f z.1 + u z.2) (fun z => g z.1 + v z.2)
      (x+x') (y+y') (q+q') := by
  have hu : Measurable (fun z : Ω × Λ => f z.1 + u z.2) := (a.first.comp measurable_fst).add (b.first.comp measurable_snd)
  have hv : Measurable (fun z : Ω × Λ => g z.1 + v z.2) := (a.second.comp measurable_fst).add (b.second.comp measurable_snd)
  refine ⟨hu,hv,fun L => ?_⟩
  rw [charFunDual_apply,integral_map (hu.prodMk hv).aemeasurable (by fun_prop)]
  have he : varianceForm (x+x') (y+y') (q+q') L =
      varianceForm x y q L + varianceForm x' y' q' L := by unfold varianceForm;ring
  rw [he,cf_add,←a.integral_cf L,←b.integral_cf L,←integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  change Complex.exp ((L ((f z.1,g z.1)+(u z.2,v z.2)) : ℂ)*Complex.I) = _
  rw [map_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem transfer (b : Signal ν u v x y q) (H : ℝ × ℝ → ℝ) (hH : Measurable H) :
    (∫ z, H (f z,g z) ∂μ) = ∫ z, H (u z,v z) ∂ν := by
  have h : μ.map (fun z => (f z,g z)) = ν.map (fun z => (u z,v z)) :=
    Measure.ext_of_charFunDual (funext fun L => (a.law L).trans (b.law L).symm)
  rw [← integral_map (a.first.prodMk a.second).aemeasurable hH.aestronglyMeasurable,h,
    integral_map (b.first.prodMk b.second).aemeasurable hH.aestronglyMeasurable]

end Signal
end Lloyd.Joint
#print axioms Lloyd.Joint.Signal.add
#print axioms Lloyd.Joint.Signal.transfer
