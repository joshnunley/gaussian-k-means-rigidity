import JointRowLaw
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}

def expectedJet (C : κ → κ → ℝ) (w : Weights κ) (p t : ℝ) :=
  1 + (p*w.avg (fun i => C i i) + p*(p-1)*w.avg (fun i => w.avg (C i)))*t^2/2

theorem Weights.avg_cont (w : Weights κ) : Continuous w.avg := by
  unfold Weights.avg;fun_prop

theorem Weights.insert_meas (w : Weights κ) (p t : ℝ) :
    Measurable (w.insertRow p t) := by
  unfold Weights.insertRow Weights.avg;fun_prop

theorem Weights.approx_cont (w : Weights κ) (p t : ℝ) : Continuous (w.approxRow p t) := by
  unfold Weights.approxRow Weights.avg jet;fun_prop

namespace RowLaw
variable (a : RowLaw μ Y C B)
include a

omit [IsProbabilityMeasure μ] in
theorem mean_zero (w : Weights κ) : (∫ z, w.avg (Y z) ∂μ) = 0 := by
  rw [w.avg_integral a.first]
  simp_rw [a.zero,w.const]

theorem jet_integral (w : Weights κ) (p t : ℝ) :
    Integrable (fun z => w.approxRow p t (Y z)) μ ∧
    (∫ z, w.approxRow p t (Y z) ∂μ) = expectedJet C w p t := by
  obtain ⟨hb,hb'⟩ := a.sq_mean w
  obtain ⟨hc,hc'⟩ := a.mean_sq w
  have hl : Integrable (fun z => 1+p*t*w.avg (Y z)) μ :=
    (integrable_const _).add ((w.avg_int a.first).const_mul _)
  have hr : Integrable (fun z => (p*w.avg (fun i => Y z i ^ 2) +
      p*(p-1)*w.avg (Y z)^2)*t^2/2) μ :=
    (((hb.const_mul p).add (hc.const_mul (p*(p-1)))).mul_const _).div_const _
  refine ⟨hl.add hr,?_⟩
  unfold Weights.approxRow jet
  rw [integral_add hl hr,integral_add (integrable_const _) ((w.avg_int a.first).const_mul _),
    integral_const_mul,a.mean_zero,integral_div,integral_mul_const,
    integral_add (hb.const_mul _) (hc.const_mul _),integral_const_mul,integral_const_mul,hb',hc',
    integral_const,probReal_univ,one_smul,mul_zero,add_zero]
  rfl

omit [IsProbabilityMeasure μ] in
theorem high_mean (w : Weights κ) :
    Integrable (fun z => w.avg (fun i => exp (12*|Y z i|))) μ ∧
    (∫ z, w.avg (fun i => exp (12*|Y z i|)) ∂μ) ≤ B := by
  refine ⟨w.avg_int (Y := fun z i => exp (12*|Y z i|)) a.high,?_⟩
  rw [w.avg_integral (Y := fun z i => exp (12*|Y z i|)) a.high]
  exact (w.mono a.bound).trans_eq (w.const B)

end RowLaw
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.RowLaw.jet_integral
