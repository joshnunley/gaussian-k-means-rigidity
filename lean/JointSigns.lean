import JointLevels

open Finset Function
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {G P : ι → ι → ℝ} {i j k : ι} {r s t : ℝ}

omit [Fintype ι] in
/-- Choose one common point from each nonempty class. -/
theorem anchors (R : ι → ι → Prop) (hr : ∀ i, R i i)
    (hs : ∀ i j, R i j → R j i) (ht : ∀ i j k, R i j → R j k → R i k) :
    ∃ a : ι → ι, (∀ i, R i (a i)) ∧ (∀ i j, R i j ↔ a i = a j) := by
  let pick (S : Set ι) (h : S.Nonempty) := Classical.choose h
  let a := fun i => pick {j | R i j} ⟨i,hr i⟩
  have ha (i : ι) : R i (a i) := Classical.choose_spec (show {j | R i j}.Nonempty from ⟨i,hr i⟩)
  refine ⟨a,ha,fun i j => ⟨fun h => ?_,fun h => ?_⟩⟩
  · have he : {k | R i k} = {k | R j k} := by
      ext k
      exact ⟨ht j i k (hs _ _ h),ht i j k h⟩
    unfold a
    congr 1
  apply ht i (a j) j _ (hs _ _ (ha j))
  rw [←h]
  exact ha i

omit [Fintype ι] in
theorem aligned (hp : UnitData P) (h : Coherent P) : Hierarchy P := by
  obtain ⟨a,ha,he⟩ := anchors (fun i j => 0 < |P i j|) (fun i => by simp [hp.diag])
    (fun i j hij => by rw [hp.sym j];exact hij)
    (fun i j k hij hjk => (lt_min hij hjk).trans_le (h i k j hij hjk).1)
  let σ := fun i => phase (P i (a i))
  refine ⟨σ,fun i => phase_sq _,?_,?_⟩
  · intro i j
    rcases (abs_nonneg (P i j)).eq_or_lt with hz|hz
    · simp [abs_eq_zero.mp hz.symm]
    have hj : 0 < |P (a i) j| := by rw [hp.sym, (he _ _).mp hz];exact ha j
    have hs : σ i * σ j = phase (P i j) := by
      rw [(h i j (a i) (ha i) hj).2,hp.sym (a i) j]
      unfold σ
      rw [(he _ _).mp hz]
    rw [hs,←mul_one |P i j|,←phase_sq (P i j)]
    linarith only [congrArg (fun x : ℝ => phase (P i j)*x) (phase_abs (P i j))]
  intro i j k
  by_cases hl : 0 < min |P i k| |P k j|
  · exact (h i j k (lt_min_iff.mp hl).1 (lt_min_iff.mp hl).2).1
  exact (le_of_not_gt hl).trans (abs_nonneg _)

theorem hierarchy_of_slices (hp : UnitData P) (h : Slices P) : Hierarchy P :=
  aligned hp (slice_coherence hp h)

end Lloyd.Joint
#print axioms Lloyd.Joint.anchors
#print axioms Lloyd.Joint.aligned
#print axioms Lloyd.Joint.hierarchy_of_slices

