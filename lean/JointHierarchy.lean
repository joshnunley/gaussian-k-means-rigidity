import JointBlocks

open Finset Function
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {G P : ι → ι → ℝ} {i j k : ι} {r s t : ℝ}

theorem split_level (h₁ : PSD (fun i j => clip P r i j - clip P s i j))
    (h₂ : PSD (fun i j => clip P t i j - clip P r i j)) :
    PSD (fun i j => clip P t i j - clip P s i j) := by
  intro v
  have he := add_nonneg (h₁ v) (h₂ v)
  unfold bil at he ⊢
  simpa only [mul_sub,sum_sub_distrib,sub_add_sub_cancel'] using he

theorem hierarchy_increments (hp : UnitData P) (hh : Hierarchy P) : Increments P := by
  classical
  have aux (S : Finset ℝ) : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      (∀ i j, s < |P i j| → |P i j| < t → |P i j| ∈ S) →
      PSD (fun i j => clip P t i j - clip P s i j) := by
    induction S using Finset.induction_on with
    | empty =>
      intro s t hs hst ht he
      rcases hst.eq_or_lt with h|h
      · subst t;intro v;simp [bil]
      exact clip_step hp hh hs h ht (fun i j hi => le_of_not_gt fun hj =>
        notMem_empty _ (he i j hi hj))
    | @insert r S _ ih =>
      intro s t hs hst ht he
      have ha (i j : ι) (hi : s < |P i j|) (hj : |P i j| < t) (hne : |P i j| ≠ r) :=
        (mem_insert.mp (he i j hi hj)).resolve_left hne
      by_cases hr : s < r ∧ r < t
      · exact split_level
          (ih s r hs hr.1.le (hr.2.le.trans ht)
            (fun i j hi hj => ha i j hi (hj.trans hr.2) hj.ne))
          (ih r t (hs.trans hr.1.le) hr.2.le ht
            (fun i j hi hj => ha i j (hr.1.trans hi) hj hi.ne'))
      exact ih s t hs hst ht fun i j hi hj =>
        ha i j hi hj (fun hz => hr (hz ▸ (show s < |P i j| ∧ |P i j| < t from ⟨hi,hj⟩)))
  intro s t hs hst ht
  exact aux (univ.image fun z : ι × ι => |P z.1 z.2|) s t hs hst ht
    (fun i j _ _ => mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)

theorem slices_of_increments (hp : UnitData P) (h : Increments P) : Slices P := by
  intro i r hr hu
  have hd (j : ι) : clip P r j j = r := by
    simp [clip,hp.diag,phase,min_eq_left hu]
  refine ⟨clip P r,fun j k => by unfold clip;rw [hp.sym j k],?_,hd i,?_⟩
  · have hz : ∀ i j, clip P 0 i j = 0 := fun i j => by
      rw [clip,min_eq_left (abs_nonneg _),mul_zero]
    simpa only [hz,sub_zero] using h 0 r le_rfl hr.le hu
  intro j k
  rw [hd];rfl

/-- Characterization of finite signed hierarchies, allowing zero
overlaps, coincident indices and a different clock for each fit. -/
theorem signed_rigidity (hp : UnitData P) :
    Slices P ↔ Hierarchy P := by
  exact ⟨hierarchy_of_slices hp,fun h => slices_of_increments hp (hierarchy_increments hp h)⟩

theorem hierarchy_iff_psd_growth (hp : UnitData P) :
    Hierarchy P ↔ Increments P :=
  ⟨hierarchy_increments hp,fun h => hierarchy_of_slices hp (slices_of_increments hp h)⟩

end Lloyd.Joint
#print axioms Lloyd.Joint.signed_rigidity
#print axioms Lloyd.Joint.hierarchy_iff_psd_growth

