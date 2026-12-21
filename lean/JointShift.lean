import JointPartition
open scoped ENNReal
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}

def ShiftLE (μ : Measure Ω) (ν : Measure Λ) (Y : Ω → κ → ℝ) (Z : Λ → κ → ℝ)
    (F : (κ → ℝ) → ℝ≥0∞) (c : ℝ≥0∞) : Prop :=
  ∀ v, (∫⁻ z, F (v+Y z) ∂μ) ≤ c * ∫⁻ z, F (v+Z z) ∂ν

def fracNN (p : ℝ) (v : κ → ℝ) := ENNReal.ofReal (fraction p v)

theorem fracNN_meas (p : ℝ) : Measurable (fracNN (κ := κ) p) :=
  (fraction_meas p).ennreal_ofReal

theorem RowLaw.shift_formula [Nonempty κ] (a : RowLaw μ Y C B) (v : κ → ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∫⁻ z, fracNN p (v + t • Y z) ∂μ) =
      ENNReal.ofReal (fraction p v * ∫ z, (gibbs v).insertRow p t (Y z) ∂μ) := by
  have hi := (a.insert_estimate (gibbs v) hp hp' ht hu).1
  have hj : Integrable (fun z => fraction p (v+t • Y z)) μ := by
    simp_rw [fraction_insert]
    exact hi.const_mul _
  have hn : 0 ≤ᵐ[μ] fun z => fraction p (v+t • Y z) :=
    Filter.Eventually.of_forall fun _ => rpow_nonneg (part_pos _).le _
  unfold fracNN
  rw [←ofReal_integral_eq_lintegral_ofReal hj hn]
  simp_rw [fraction_insert,integral_const_mul]

theorem RowLaw.shift [Nonempty κ] (a : RowLaw μ Y C B) (b : RowLaw ν Z C B) (hb : 0 ≤ B)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ShiftLE μ ν (fun z => t • Y z) (fun z => t • Z z)
      (fracNN p) (ENNReal.ofReal (1+68*t^3*B)) := by
  intro v
  rw [a.shift_formula v hp hp' ht hu,b.shift_formula v hp hp' ht hu,
    ←ENNReal.ofReal_mul (by positivity),mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (a.replace b (gibbs v) hb hp hp' ht hu) (rpow_nonneg (part_pos _).le _))

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.RowLaw.shift
