import JointInsert
import JointField
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}

/-- The two row laws will share these bounds and the indicated covariance.
The exponential moment constant B is independent of the net size. -/
structure RowLaw (μ : Measure Ω) (Y : Ω → κ → ℝ) (C : κ → κ → ℝ) (B : ℝ) : Prop where
  meas : Measurable Y
  first : ∀ i, Integrable (fun z => Y z i) μ
  second : ∀ i j, Integrable (fun z => Y z i * Y z j) μ
  zero : ∀ i, (∫ z, Y z i ∂μ) = 0
  pair : ∀ i j, (∫ z, Y z i * Y z j ∂μ) = C i j
  high : ∀ i, Integrable (fun z => exp (12*|Y z i|)) μ
  bound : ∀ i, (∫ z, exp (12*|Y z i|) ∂μ) ≤ B

namespace Weights
variable (w : Weights κ)

omit [IsProbabilityMeasure μ] in
theorem avg_int (ha : ∀ i, Integrable (fun z => Y z i) μ) :
    Integrable (fun z => w.avg (Y z)) μ :=
  integrable_finsetSum _ fun i _ => (ha i).const_mul _

omit [IsProbabilityMeasure μ] in
theorem avg_integral (ha : ∀ i, Integrable (fun z => Y z i) μ) :
    (∫ z, w.avg (Y z) ∂μ) = w.avg (fun i => ∫ z, Y z i ∂μ) := by
  unfold avg
  rw [integral_finsetSum _ (fun i _ => (ha i).const_mul _)]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

theorem avg_sq (f : κ → ℝ) :
    w.avg f ^ 2 = w.avg (fun i => w.avg (fun j => f i*f j)) := by
  unfold avg
  rw [sq,sum_mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

end Weights

namespace RowLaw
variable (a : RowLaw μ Y C B)
include a

omit [IsProbabilityMeasure μ] in
theorem mean_sq (w : Weights κ) :
    Integrable (fun z => w.avg (Y z) ^ 2) μ ∧
    (∫ z, w.avg (Y z) ^ 2 ∂μ) = w.avg (fun i => w.avg (C i)) := by
  have hi (i : κ) : Integrable (fun z => w.avg (fun j => Y z i * Y z j)) μ :=
    w.avg_int (Y := fun z j => Y z i * Y z j) (a.second i)
  simp_rw [w.avg_sq]
  refine ⟨w.avg_int (Y := fun z i => w.avg (fun j => Y z i * Y z j)) hi,?_⟩
  rw [w.avg_integral (Y := fun z i => w.avg (fun j => Y z i * Y z j)) hi]
  apply congrArg w.avg
  funext i
  rw [w.avg_integral (Y := fun z j => Y z i * Y z j) (a.second i)]
  simp_rw [a.pair]

omit [IsProbabilityMeasure μ] in
theorem sq_mean (w : Weights κ) :
    Integrable (fun z => w.avg (fun i => (Y z i)^2)) μ ∧
    (∫ z, w.avg (fun i => (Y z i)^2) ∂μ) = w.avg (fun i => C i i) := by
  simp_rw [sq]
  have hi := fun i => a.second i i
  refine ⟨w.avg_int (Y := fun z i => Y z i * Y z i) hi,?_⟩
  rw [w.avg_integral (Y := fun z i => Y z i * Y z i) hi]
  simp_rw [a.pair]

end RowLaw
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.RowLaw.mean_sq
