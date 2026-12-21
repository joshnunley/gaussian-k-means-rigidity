import JointPacking
open MeasureTheory Metric Real Finset
noncomputable section
namespace Lloyd.Joint
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {r : ℝ} {A : Set E} {S : Finset E}

structure Net (A : Set E) (r : ℝ) (d : ℕ) (S : Finset E) : Prop where
  inside : ∀ x ∈ S, x ∈ A
  size : (S.card : ℝ) ≤ (3/r)^d
  covers : ∀ x ∈ A, ∃ y ∈ S, dist x y ≤ r

theorem net_exists (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) (hu : r ≤ 1)
    (ha : ∀ x ∈ A, ‖x‖ ≤ 1) :
    ∃ S : Finset E, Net A r (Module.finrank ℝ E) S := by
  classical
  let B : Set ℕ := {k | ∃ S : Finset E, S.card = k ∧ Sep S r ∧ ∀ x ∈ S, x ∈ A}
  have he : B.Nonempty := ⟨0,∅,by simp [Sep]⟩
  have hb : BddAbove B := by
    refine ⟨⌈(3/r)^Module.finrank ℝ E⌉₊,?_⟩
    rintro k ⟨S,rfl,hs,ht⟩
    have hv := packing μ hr hu hs (fun x hx => ha x (ht x hx))
    exact_mod_cast hv.trans (Nat.le_ceil _)
  obtain ⟨S,hS,hs,ht⟩ := Nat.sSup_mem he hb
  refine ⟨S,ht,packing μ hr hu hs (fun x hx => ha x (ht x hx)),?_⟩
  intro x hx
  by_contra! hh
  have hne : x ∉ S := fun h => hr.not_ge (by simpa using (hh x h).le)
  have hs' : Sep (insert x S) r := by
    intro y hy z hz hne'
    rcases mem_insert.mp hy with rfl|hy₁ <;> rcases mem_insert.mp hz with rfl|hz₁
    · exact (hne' rfl).elim
    · exact (hh _ hz₁).le
    · rw [dist_comm];exact (hh _ hy₁).le
    exact hs y hy₁ z hz₁ hne'
  have hin : S.card+1 ∈ B := by
    refine ⟨insert x S,card_insert_of_notMem hne,hs',?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hx
    exact ht y hy
  have hlt := le_csSup hb hin
  omega

theorem sphere_net {d : ℕ} (hr : 0 < r) (hu : r ≤ 1) :
    ∃ S : Finset (Space d), Net {x : Space d | ‖x‖ = 1} r d S := by
  have h := net_exists (volume : Measure (Space d)) hr hu
    (A := {x : Space d | ‖x‖ = 1}) (fun _ hx => le_of_eq hx)
  simpa only [Space,finrank_euclideanSpace_fin] using h

end Lloyd.Joint
#print axioms Lloyd.Joint.sphere_net
