import JointShiftProd
open scoped ENNReal
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}
variable {F : (κ → ℝ) → ℝ≥0∞} {c : ℝ≥0∞}

abbrev copies (μ : Measure Ω) (n : ℕ) :=
  Measure.pi (fun _ : Fin n => μ)
def totalRow (Y : Ω → κ → ℝ) (n : ℕ) (z : Fin n → Ω) := ∑ i, Y (z i)

theorem total_meas (hy : Measurable Y) (n : ℕ) : Measurable (totalRow Y n) := by
  unfold totalRow;fun_prop

theorem split_row (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (Y : Ω → κ → ℝ)
    (G : (κ → ℝ) → ℝ≥0∞) :
    (∫⁻ z, G (totalRow Y (n+1) z) ∂copies μ (n+1)) =
      ∫⁻ z, G (Y z.1 + totalRow Y n z.2) ∂μ.prod (copies μ n) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  unfold copies
  rw [←h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp only [totalRow,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.sum_univ_succ,Fin.insertNth_zero,Fin.zero_succAbove,Fin.cons_zero,Fin.cons_succ,
    Equiv.coe_fn_mk,cast_eq]

theorem ShiftLE.iid (a : ShiftLE μ ν Y Z F c) (hf : Measurable F)
    (hy : Measurable Y) (hz : Measurable Z) (hc : c ≠ ⊤) (n : ℕ) :
    ShiftLE (copies μ n) (copies ν n) (totalRow Y n) (totalRow Z n) F (c^n) := by
  induction n with
  | zero =>
    intro v
    simp [totalRow]
  | succ n ih =>
    intro v
    have h := a.prod ih hf hy hz (total_meas hy n) (total_meas hz n)
      hc (ENNReal.pow_ne_top hc)
    rw [split_row μ n Y (fun y => F (v+y)),split_row ν n Z (fun y => F (v+y)),pow_succ']
    exact h v

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.ShiftLE.iid
