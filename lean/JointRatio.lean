import JointForm

noncomputable section
namespace Lloyd.Joint
variable {x u b r : ℝ}

/-- Exact fourth-power identity for the arcsine slope ratio.
At b = 1 the ratio is defined to be 1. -/
def SlopeRatio (x u b r : ℝ) : Prop :=
  0 ≤ r ∧ (b = 1 → r = 1) ∧
  r^4 * (1-b^2)^2 = (1-x^2)*(1-u^2)

theorem ratio_defect (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hb : 0 ≤ b) (hbu : b^2 ≤ x*u) :
    (x-b)^2 ≤ (1-b^2)^2 - (1-x^2)*(1-u^2) := by
  have hq : 0 ≤ (1-x^2)*((x*u)^2 - (b^2)^2) :=
    mul_nonneg (by nlinarith) (sub_nonneg.mpr (pow_le_pow_left₀ (sq_nonneg b) hbu 2))
  rcases hx.eq_or_lt with h|h
  · rw [←h,zero_mul] at hbu
    have hz : b = 0 := by nlinarith
    rw [hz,←h]
    nlinarith [sq_nonneg u]
  apply le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
  have he : 0 ≤ (x-b)^2 * ((x+b)^2-x^2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  linarith only [he,hq]

theorem ratio_gap (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hbu : b^2 ≤ x*u)
    (hr : SlopeRatio x u b r) :
    r ≤ 1 ∧ (x-b)^2 ≤ 4*(1-r) := by
  have he := ratio_defect hx hx' hb hbu
  rw [← hr.2.2] at he
  have hr' : r ≤ 1 := by
    rcases hb'.eq_or_lt with h|h
    · exact (hr.2.1 h).le
    have hp : 0 < (1-b^2)^2 := pow_pos (by nlinarith) _
    have ht : r^4 ≤ 1 := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [he,sq_nonneg (x-b)]
    by_contra! hg
    have hg' : (1:ℝ)^4 < r^4 := pow_lt_pow_left₀ hg zero_le_one (by decide)
    norm_num at hg'
    exact hg'.not_ge ht
  refine ⟨hr',?_⟩
  have hs : r^4 ≤ 1 := pow_le_one₀ hr.1 hr'
  have hq := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 1 - (1-b^2)^2 by nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ 1-b^2 by nlinarith)])
  have hv : 0 ≤ (1-r)^2 * (r^2+2*r+3) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [hr.1])
  linarith only [he,hq,hv]

end Lloyd.Joint
#print axioms Lloyd.Joint.ratio_gap
