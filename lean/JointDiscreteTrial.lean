import JointSchedule
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Heat
variable {d : ℕ} {κ : Type} [Fintype κ] {V : κ → ι → Space d}
    {F : Flow κ a} {D : κ → κ → ℝ} {c r : ℝ}
variable {w : ι → ℝ} {P Q R : ι → ι → ℝ} {H η β p : ℝ}
variable {l : ℝ}

variable {δ : ℝ} {n N : ℕ → ℕ}

omit [DecidableEq ι] in
theorem slack_choice (ha : 0 < a) (hH : 0 ≤ H) (hδ : 0 < δ)
    (w : ι → ℝ) (A : Matrix ι ι ℝ) :
    ∃ β η, a ≤ β ∧ 0 < η ∧ slack w β H η A ≤ 2*δ := by
  let β := a+2*H/δ
  have hb : a ≤ β := le_add_of_nonneg_right (by positivity)
  have hb' := ha.trans_le hb
  let C := mass A+2*β*(∑ i, w i)^2
  have hm := mass_nn A
  have hc : 0 ≤ C := by unfold C;positivity
  refine ⟨β,δ/(1+C),hb,by positivity,?_⟩
  have he : 2*(H/β) ≤ δ := by
    rw [←mul_div_assoc,div_le_iff₀ hb']
    unfold β
    rw [mul_add,mul_div_cancel₀ _ hδ.ne']
    exact le_add_of_nonneg_left (by positivity)
  have hg := mul_le_mul_of_nonneg_left (show C ≤ 1+C from le_add_of_nonneg_left zero_le_one)
    (show 0 ≤ δ/(1+C) by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at hg
  change 2*(H/β)+δ/(1+C)*C ≤ _
  linarith only [he,hg]

theorem Schedule.trial (h : Schedule w l a P A r) (hw : ∀ i, 0 ≤ w i) :
    TrialBound P w ((pairing P A+r)/2) := by
  intro H δ hH hδ
  obtain ⟨hl,hle,_,_⟩ := h.facts
  obtain ⟨β,η,hb,he,hs⟩ := slack_choice (hl.trans_le hle) hH hδ w A
  have hp := hl.trans_le (hle.trans hb)
  refine ⟨β,l/β,η,hp,div_pos hl hp,(div_le_one hp).mpr (hle.trans hb),he,?_⟩
  intro d hd κ _ _ hc V hv
  obtain ⟨u,hu,hg⟩ := h.gaussian hw hb hc hv
  refine ⟨u,hu,hg.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith only [hs]) (by positivity)) (by positivity)

/-- Every positive-rate finite path gives the full-sample upper
comparison at every persistent threshold. -/
theorem Schedule.upper (h : Schedule w l a P A r) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) (hr : Regime n N) {y : ι → ℝ} (hy : Persistent n N P y) :
    2*(∑ i, w i*y i) ≤ pairing P A+r := by
  linarith only [(h.trial hw).transfer hr hw hs hy]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Schedule.trial
#print axioms Lloyd.Joint.Trial.Quad.Schedule.upper
