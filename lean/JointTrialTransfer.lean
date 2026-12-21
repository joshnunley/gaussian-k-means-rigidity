import JointPersistent
open Real Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial
variable {ι : Type} [Fintype ι] {w z : ι → ℝ} {P : ι → ι → ℝ}
    {n d : ℕ → ℕ} {U η τ β p r δ : ℝ}

theorem momentTest.shrink {H η' : ℝ} {d : ℕ} (h : momentTest w P d H η p β U)
    (he : η' ≤ η) : momentTest w P d H η' p β U := by
  intro κ _ _ hc A ha
  exact h κ hc A (fun i => ⟨(ha i).1,fun s t => ((ha i).2 s t).trans he⟩)

theorem fixed_window {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ β)
    (ht : β*ratioND n d ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hm : (dataLaw n d).real {X | ¬Arc.Modulus (score X) r τ} ≤ 6*exp (-(d:ℝ)))
    (h : momentTest w P d (entropy ι r) η p β U) (z : ι → ℝ) :
    (dataLaw n d).real {X | achieves P z η X} ≤ 6*exp (-(d:ℝ)) +
      exp (d*(replacementLoss w β*ratioND n d+p*β*U-
        p*β*((∑ i, w i*z i) - (∑ i, w i)*(η+τ)))) := by
  obtain ⟨S,hS⟩ := window_net P η d hr hr'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hm (net_upper hn hd hw hs hp hp' hb ht hr hS h _)))
  intro X hX
  exact or_iff_not_imp_left.mpr fun hh => window_transfer hw hS (not_not.mp hh) hX

theorem radius_choice (hτ : 0 < τ) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ ∀ n d : ℕ, 0 < n → 0 < d →
      (dataLaw n d).real {X | ¬Arc.Modulus (score X) r τ} ≤ 6*exp (-(d:ℝ)) := by
  obtain ⟨r,hr,hm⟩ := score_modulus hτ
  refine ⟨min r 1,by positivity,min_le_right _ _,fun n d hn hd => ?_⟩
  refine (measureReal_mono ?_).trans (hm n d hn hd)
  intro X hX hg
  exact hX fun x y hx hy h => hg x y hx hy (h.trans (min_le_left _ _))

/-- Arbitrary finite-net Gaussian moment bounds imply the weighted
constraint on all positive-limsup sample thresholds. -/
theorem TrialBound.transfer (a : Regime n d) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i)
    (ha : Persistent n d P z) (h : TrialBound P w U) :
    (∑ i, w i*z i) ≤ U := by
  by_contra! hv
  let δ := ((∑ i, w i*z i)-U)/4
  have hδ : 0 < δ := div_pos (sub_pos.mpr hv) (by norm_num)
  let τ := δ/(∑ i, w i)
  have hτ : 0 < τ := div_pos hδ hs
  obtain ⟨r,hr,hr',hm⟩ := radius_choice hτ
  obtain ⟨β,p,η,hb,hp,hp',hη,hg⟩ := h (entropy ι r) δ (by unfold entropy;positivity) hδ
  have hq : 0 < p*β*δ/2 := by positivity
  apply persistent_contra a ha (show 0 < min η τ by positivity) hq
  filter_upwards [a.positive,replacement_small a hq β w] with k hk he
  apply (fixed_window hk.1 hk.2 hw hs hp.le hp' hb.le he.1 hr hr'
    (hm _ _ hk.1 hk.2) ((hg _ hk.2).shrink (min_le_left η τ)) z).trans
  apply add_le_add le_rfl
  rw [exp_le_exp,neg_mul,←mul_neg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hl : (∑ i, w i)*(min η τ+τ) ≤ 2*δ := by
    have he' : (∑ i, w i)*τ = δ := mul_div_cancel₀ _ hs.ne'
    linarith only [he',mul_le_mul_of_nonneg_left (min_le_right η τ) hs.le]
  have hs' : U+δ-((∑ i, w i*z i)-(∑ i, w i)*(min η τ+τ)) ≤ -δ := by
    unfold δ at *;linarith only [hl]
  linarith only [he.2,mul_le_mul_of_nonneg_left hs' (mul_nonneg hp.le hb.le)]

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.TrialBound.transfer
