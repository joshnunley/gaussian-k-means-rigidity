import JointScoreMGF
import JointTypical
open Finset
open ProbabilityTheory Real MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ≥0}
variable {n d : ℕ} {x y : Space d}

variable {L : ℝ}

theorem net_fixed (hn : 0 < n) (hd : 0 < d) (hl : 2 ≤ L)
    {S : Finset (Space d)} (hs : Net {x | ‖x‖ = 1} 1 d S) :
    (dataLaw n d).real {X | ∃ x ∈ S, 4*L ≤ |score X x|} ≤ 2*exp (-L^2*d) := by
  let B := fun x : Space d => {X : Sample n d | 4*L ≤ |score X x|}
  have hL : 0 < L := by linarith
  have he (x : Space d) (hx : x ∈ S) :
      (dataLaw n d).real (B x) ≤ 2*exp (-(4*L)^2*d/4) :=
    score_fixed hn hd (hs.inside _ hx) (by positivity)
  have ht : {X : Sample n d | ∃ x ∈ S, 4*L ≤ |score X x|} ⊆ ⋃ x ∈ S, B x := by
    rintro X ⟨x,hx,h⟩
    exact Set.mem_iUnion₂.mpr ⟨x,hx,h⟩
  refine (measureReal_mono ht (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum he).trans ?_))
  rw [sum_const,nsmul_eq_mul]
  have hg : (S.card:ℝ) ≤ exp ((d:ℝ) * L^2) := by
    rw [exp_nat_mul]
    exact hs.size.trans (pow_le_pow_left₀ (by norm_num)
      (by nlinarith only [hl,add_one_le_exp (L^2)]) d)
  refine (mul_le_mul_of_nonneg_right hg (by positivity)).trans ?_
  rw [mul_left_comm,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  linarith only [mul_nonneg (sq_nonneg L) (Nat.cast_nonneg d)]

theorem score_uniform_bound (hn : 0 < n) (hd : 0 < d) (hl : 2 ≤ L) :
    (dataLaw n d).real {X | ¬∀ v, ‖v‖ = 1 → |score X v| ≤ 112*L} ≤ 8*exp (-L^2*d) := by
  obtain ⟨S,hs⟩ := sphere_net (d := d) zero_lt_one le_rfl
  have h₁ := net_fixed hn hd hl hs
  have h₂ := uniform_score hn hd zero_lt_one le_rfl (show 1 ≤ L by linarith)
    (by nlinarith only [hl,add_one_le_exp (L^2)])
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans (by linarith)))
  intro X h
  by_cases ha : ∃ x ∈ S, 4*L ≤ |score X x|
  · exact Or.inl ha
  apply Or.inr
  intro hc
  apply h
  intro v hv
  obtain ⟨x,hx,hd'⟩ := hs.covers v hv
  have hb : |score X x| < 4*L := lt_of_not_ge fun he => ha ⟨x,hx,he⟩
  have h₃ := hc v x hv (hs.inside x hx) hd'
  have h₄ := hc x v (hs.inside x hx) hv ((dist_comm _ _).le.trans hd')
  exact abs_le.mpr ⟨by linarith only [h₄,(abs_lt.mp hb).1],
    by linarith only [h₃,(abs_lt.mp hb).2]⟩

end Lloyd.Joint
#print axioms Lloyd.Joint.score_uniform_bound
