import JointPowerError
import JointExpEnvelope
import JointAverage
open Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ]
namespace Weights
variable (w : Weights κ) {p t : ℝ}

def insertRow (p t : ℝ) (y : κ → ℝ) := (w.avg fun i => exp (t*y i))^p

def approxRow (p t : ℝ) (y : κ → ℝ) := jet p t (w.avg y) (w.avg fun i => y i^2)

theorem insert_lower (hp : 0 ≤ p) (t : ℝ) (y : κ → ℝ) :
    p*t*w.avg y + 1 ≤ w.insertRow p t y := by
  have h := w.exp_avg fun i => t*y i
  rw [w.scale] at h
  refine (add_one_le_exp _).trans ?_
  have he := rpow_le_rpow (exp_pos _).le h hp
  rwa [←exp_mul,show t*w.avg y*p = p*t*w.avg y by ring] at he

/-- The error depends on the weighted average of scalar exponential
moments, uniformly in the number of net points. -/
theorem insert_error (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1)
    (y : κ → ℝ) :
    |w.insertRow p t y - w.approxRow p t y| ≤
      34 * t^3 * w.avg (fun i => exp (12*|y i|)) := by
  let M := w.avg fun i => envelope (y i)
  let x := w.avg (fun i => exp (t*y i)) - 1
  have hM : 1 ≤ M := (w.const 1).symm.le.trans (w.mono fun i => envelope_one (y i))
  have ha : |w.avg y| ≤ M := w.abs_le_avg (fun i => envelope_abs _)
  have hz : 1+x = w.avg (fun i => exp (t*y i)) := add_sub_cancel _ _
  have h0 : 0 ≤ 1+x := by
    rw [hz]
    exact (exp_pos _).le.trans (w.exp_avg _)
  have h1 : |x| ≤ t*M := by
    have h := w.abs_le_avg (fun i => exp_first ht hu (y i))
    rw [w.sub,w.const,w.scale] at h
    exact h
  have h2 : |x-t*w.avg y| ≤ t^2*M := by
    have h := w.abs_le_avg (fun i => exp_second ht hu (y i))
    rw [w.sub,w.add,w.const,w.scale,w.scale,←sub_sub] at h
    exact h
  have h3 : |x-(t*w.avg y+t^2/2*w.avg (fun i => y i^2))| ≤ t^3*M := by
    have h := w.abs_le_avg (fun i => exp_third ht hu (y i))
    rw [w.sub,w.add,w.add,w.const,w.scale,w.scale,w.scale,add_assoc,←sub_sub] at h
    exact h
  have h := jet_bound ht hp hp' hM ha h0 h1 h2 h3
  rw [hz] at h
  have hj : M^3 ≤ w.avg (fun i => exp (12*|y i|)) := by
    have hq := w.cube (f := fun i => envelope (y i))
      (fun i => zero_le_one.trans (envelope_one _))
    simpa only [envelope_cube] using hq
  exact h.trans (mul_le_mul_of_nonneg_left hj (by positivity))

end Weights
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Weights.insert_error
#print axioms Lloyd.Joint.Trial.Weights.insert_lower
