import JointInsertMean
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}

namespace RowLaw
variable (a : RowLaw μ Y C B)
include a

theorem insert_estimate (w : Weights κ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Integrable (fun z => w.insertRow p t (Y z)) μ ∧
    |(∫ z, w.insertRow p t (Y z) ∂μ) - expectedJet C w p t| ≤ 34*t^3*B := by
  let F := fun z => w.insertRow p t (Y z)
  let G := fun z => w.approxRow p t (Y z)
  let H := fun z => w.avg (fun i => exp (12*|Y z i|))
  obtain ⟨hg,hg'⟩ := a.jet_integral w p t
  obtain ⟨hh,hh'⟩ := a.high_mean w
  have h (z : Ω) : ‖F z - G z‖ ≤ 34*t^3*H z := by
    rw [Real.norm_eq_abs];exact w.insert_error hp hp' ht hu _
  have hi : Integrable (fun z => F z - G z) μ := by
    refine (hh.const_mul (34*t^3)).mono' ?_ (Filter.Eventually.of_forall h)
    exact (((w.insert_meas p t).comp a.meas).sub
      ((w.approx_cont p t).measurable.comp a.meas)).aestronglyMeasurable
  have hf : Integrable F μ := by
    have hj : Integrable (fun z => F z - G z + G z) μ := hi.add hg
    simpa only [sub_add_cancel] using hj
  refine ⟨hf,?_⟩
  change |(∫ z, F z ∂μ) - _| ≤ _
  rw [←hg',←integral_sub hf hg,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm
    (hh.const_mul (34*t^3)) h).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh' (by positivity)

theorem insert_one (w : Weights κ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 ≤ ∫ z, w.insertRow p t (Y z) ∂μ := by
  have hi := (a.insert_estimate w hp hp' ht hu).1
  have hj : Integrable (fun z => p*t*w.avg (Y z)+1) μ :=
    ((w.avg_int a.first).const_mul _).add (integrable_const _)
  have h := integral_mono hj hi (fun z => w.insert_lower hp t (Y z))
  rw [integral_add ((w.avg_int a.first).const_mul _) (integrable_const _),
    integral_const_mul,a.mean_zero,mul_zero,zero_add,integral_const,probReal_univ,one_smul] at h
  exact h

theorem replace (b : RowLaw ν Z C B) (w : Weights κ) (hb : 0 ≤ B)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∫ z, w.insertRow p t (Y z) ∂μ) ≤
      (1+68*t^3*B) * (∫ z, w.insertRow p t (Z z) ∂ν) := by
  have h₁ := (abs_le.mp (a.insert_estimate w hp hp' ht hu).2).2
  have h₂ := (abs_le.mp (b.insert_estimate w hp hp' ht hu).2).1
  have h₃ := mul_le_mul_of_nonneg_left (b.insert_one w hp hp' ht hu)
    (show 0 ≤ 68*t^3*B by positivity)
  linarith only [h₁,h₂,h₃]

end RowLaw
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.RowLaw.replace
