import JointPivot
open Finset
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} {P : ι → ι → ℝ} {i j l : ι} {r t : ℝ} {m n : ℕ}

def Hop (P : ι → ι → ℝ) (t : ℝ) : ℕ → ι → ι → Prop
  | 0, i, j => i = j
  | n+1, i, j => ∃ l, Hop P t n i l ∧ t ≤ |P l j|

def Reach (P : ι → ι → ℝ) (t : ℝ) (i j : ι) := ∃ n, Hop P t n i j

theorem Hop.one (he : t ≤ |P i j|) : Hop P t 1 i j := ⟨i,rfl,he⟩

theorem Hop.cat (h : Hop P t m i j) (k : Hop P t n j l) : Hop P t (m+n) i l := by
  induction n generalizing l with
  | zero => change j = l at k;subst l;exact h
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := k
    exact ⟨v,ih hv,he⟩

theorem Hop.split (h : Hop P t (m+n) i j) :
    ∃ k, Hop P t m i k ∧ Hop P t n k j := by
  induction n generalizing j with
  | zero => exact ⟨j,h,rfl⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := h
    obtain ⟨k,hk,hk'⟩ := ih hv
    exact ⟨k,hk,v,hk',he⟩

theorem Hop.pad (hp : UnitData P) (ht : t ≤ 1)
    (h : Hop P t m i j) (hm : m ≤ n) : Hop P t n i j := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ⟨j,ih,by simpa [hp.diag] using ht⟩

theorem Hop.reverse (hp : UnitData P) (h : Hop P t n i j) : Hop P t n j i := by
  induction n generalizing j with
  | zero => exact Eq.symm (show i = j from h)
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := h
    rw [hp.sym] at he
    rw [Nat.add_comm]
    exact (Hop.one he).cat (ih hv)

theorem Reach.down (h : Reach P t i j) (hr : r ≤ t) : Reach P r i j := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  induction n generalizing j with
  | zero => exact hn
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := hn
    exact ⟨v,ih hv,hr.trans he⟩

theorem Reach.stable (hp : UnitData P) (ht : t ≤ 1)
    (hst : ∀ l, Hop P t (n+1) i l → Hop P t n i l) (h : Reach P t i j) : Hop P t n i j := by
  obtain ⟨k,hk⟩ := h
  induction k generalizing j with
  | zero => exact Hop.pad hp ht hk (Nat.zero_le _)
  | succ k ih =>
    obtain ⟨l,hl,he⟩ := hk
    exact hst _ ⟨l,ih hl,he⟩

variable [Fintype ι]

/-- Reachability stabilizes in at most m steps. Each strict change
in the reachable set introduces at least one new vertex. -/
theorem Reach.short (hp : UnitData P) (ht : t ≤ 1) (h : Reach P t i j) :
    Hop P t (Fintype.card ι) i j := by
  classical
  let B := fun n => univ.filter (Hop P t n i)
  have hb (n : ℕ) (k : ι) : k ∈ B n ↔ Hop P t n i k := by simp [B]
  by_contra hf
  have hc (n : ℕ) (hn : n ≤ Fintype.card ι) : n < (B n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨i,(hb _ _).mpr rfl⟩
    | succ n ih =>
      have hs : B n ⊂ B (n+1) := by
        refine ⟨fun k hk => (hb _ _).mpr
          (Hop.pad hp ht ((hb _ _).mp hk) (Nat.le_succ _)),?_⟩
        intro hsub
        have hst (l : ι) (hl : Hop P t (n+1) i l) : Hop P t n i l :=
          (hb _ _).mp (hsub ((hb _ _).mpr hl))
        exact hf (Hop.pad hp ht (h.stable hp ht hst) (by omega))
      exact lt_of_le_of_lt (ih (by omega)) (card_lt_card hs)
  exact (hc _ le_rfl).not_ge (card_le_univ _)

end Lloyd.Joint
#print axioms Lloyd.Joint.Reach.short
