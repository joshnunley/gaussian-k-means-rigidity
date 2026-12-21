import JointShift
open scoped ENNReal
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}
variable {F : (κ → ℝ) → ℝ≥0∞} {c e : ℝ≥0∞}
    {Ω' Λ' : Type} [MeasurableSpace Ω'] [MeasurableSpace Λ']
    {μ' : Measure Ω'} {ν' : Measure Λ'} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    {Y' : Ω' → κ → ℝ} {Z' : Λ' → κ → ℝ}

theorem ShiftLE.prod (a : ShiftLE μ ν Y Z F c) (b : ShiftLE μ' ν' Y' Z' F e)
    (hf : Measurable F) (hy : Measurable Y) (hz : Measurable Z)
    (hy' : Measurable Y') (hz' : Measurable Z') (hc : c ≠ ⊤) (he : e ≠ ⊤) :
    ShiftLE (μ.prod μ') (ν.prod ν') (fun z => Y z.1 + Y' z.2)
      (fun z => Z z.1 + Z' z.2) F (c*e) := by
  intro v
  have h₁ : Measurable (fun z : Ω × Ω' => F (v + (Y z.1 + Y' z.2))) := hf.comp (by fun_prop)
  have h₂ : Measurable (fun z : Λ × Ω' => F (v + (Z z.1 + Y' z.2))) := hf.comp (by fun_prop)
  have h₃ : Measurable (fun z : Λ × Λ' => F (v + (Z z.1 + Z' z.2))) := hf.comp (by fun_prop)
  apply le_trans (b := c * ∫⁻ z, F (v + (Z z.1 + Y' z.2)) ∂ν.prod μ')
  · rw [lintegral_prod_symm _ h₁.aemeasurable,lintegral_prod_symm _ h₂.aemeasurable,
      ←lintegral_const_mul' _ _ hc]
    apply lintegral_mono
    intro t
    simpa only [add_assoc,add_comm (Y' t)] using a (v+Y' t)
  rw [mul_assoc c]
  apply mul_le_mul_right
  rw [lintegral_prod _ h₂.aemeasurable,lintegral_prod _ h₃.aemeasurable,
    ←lintegral_const_mul' _ _ he]
  apply lintegral_mono
  intro t
  simpa only [add_assoc] using b (v+Z t)

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.ShiftLE.prod
