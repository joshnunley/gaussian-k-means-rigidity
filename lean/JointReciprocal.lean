import JointTraceCost
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Filter Topology
variable {f : ℝ → Matrix ι ι ℝ} {t : ℝ}


theorem strict_circle (ha : |a| < 1) (hb : |b| < 1) (hne : a ≠ b)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1-t)*√(1-a^2) + t*√(1-b^2) < √(1-((1-t)*a+t*b)^2) := by
  have hh := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (sq_nonneg (√(1-a^2)-√(1-b^2)))
  have hp := mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) hh
  have he : ((1-t)*√(1-a^2)+t*√(1-b^2))^2 < 1-((1-t)*a+t*b)^2 := by
    linarith only [hp,congrArg (fun x => (1-t)*x) (sq_sqrt (inner_pos ha).le),
      congrArg (fun x => t*x) (sq_sqrt (inner_pos hb).le)]
  exact lt_sqrt_of_sq_lt he

theorem recip_slope (k : ℝ) (a z : ℝ) :
    z^2/(k*slopeK a) = z^2/(k*scaleK) * √(1-a^2) := by
  rw [slopeK,←mul_div_assoc,div_div_eq_mul_div,div_mul_eq_mul_div]

theorem strict_recip (hk : 0 < k) (ha : |a| < 1) (hb : |b| < 1)
    (hne : a ≠ b) (hz : z ≠ 0) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1-t)*(z^2/(k*slopeK a))+t*(z^2/(k*slopeK b)) <
        z^2/(k*slopeK ((1-t)*a+t*b)) := by
  simp only [recip_slope k]
  have h := div_pos (sq_pos_of_ne_zero hz) (mul_pos hk scaleK_pos)
  linarith only [mul_lt_mul_of_pos_left (strict_circle ha hb hne ht) h]

theorem weak_recip (hk : 0 < k) (ha : |a| < 1) (hb : |b| < 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (z : ℝ) :
    (1-t)*(z^2/(k*slopeK a))+t*(z^2/(k*slopeK b)) ≤
        z^2/(k*slopeK ((1-t)*a+t*b)) := by
  by_cases he : a = b
  · subst b
    rw [show (1-t)*a+t*a = a by ring]
    exact le_of_eq (by ring)
  by_cases hz : z = 0
  · simp [hz]
  exact (strict_recip hk ha hb he hz ht).le

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.strict_recip
