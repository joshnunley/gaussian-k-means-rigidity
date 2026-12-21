import JointReach

open Finset
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} {P : ι → ι → ℝ} {i j k : ι} {η t : ℝ}

theorem ApproxAngles.bisect (a : ApproxAngles P η) (n : ℕ) (h : Hop P t (2^n) i j) :
    t ≤ |P i j| + n*η := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero] at h
    obtain ⟨l,hl,hp⟩ := h
    change i = l at hl
    subst l
    simpa using hp
  | succ n ih =>
    rw [pow_succ,mul_two] at h
    obtain ⟨l,hi,hj⟩ := h.split
    have he : t - n*η ≤ min |P i l| |P l j| :=
      le_min (by linarith only [ih hi]) (by linarith only [ih hj])
    rw [Nat.cast_succ]
    linarith only [he,(a i j l).1]

structure Bottleneck (P : ι → ι → ℝ) (i j : ι) (x : ℝ) : Prop where
  reach : Reach P x i j
  edge : ∃ u v, x = |P u v|
  best : ∀ u v, Reach P |P u v| i j → |P u v| ≤ x

variable [Fintype ι]

theorem bottleneck_exists (P : ι → ι → ℝ) (i j : ι) :
    ∃ x, Bottleneck P i j x := by
  classical
  let E := univ.filter (fun p : ι × ι => Reach P |P p.1 p.2| i j)
  have hE : E.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,1,Hop.one le_rfl⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_max_image E (fun p => |P p.1 p.2|) hE
  exact ⟨_,(mem_filter.mp hp).2,⟨p.1,p.2,rfl⟩,
    fun u v huv => hm (u,v) (mem_filter.mpr ⟨mem_univ _,huv⟩)⟩

def bottle (P : ι → ι → ℝ) (i j : ι) := (bottleneck_exists P i j).choose

theorem bottle_spec (P : ι → ι → ℝ) (i j : ι) : Bottleneck P i j (bottle P i j) :=
  (bottleneck_exists P i j).choose_spec

theorem bottle_ge (P : ι → ι → ℝ) (i j : ι) : |P i j| ≤ bottle P i j :=
  (bottle_spec P i j).best i j ⟨1,Hop.one le_rfl⟩

theorem bottle_nn (P : ι → ι → ℝ) (i j : ι) : 0 ≤ bottle P i j :=
  (abs_nonneg _).trans (bottle_ge P i j)

theorem bottle_le (hp : UnitData P) (i j : ι) : bottle P i j ≤ 1 := by
  obtain ⟨u,v,he⟩ := (bottle_spec P i j).edge
  rw [he]; exact hp.bound _ _

theorem bottle_diag (hp : UnitData P) (i : ι) : bottle P i i = 1 := by
  have h := bottle_ge P i i
  rw [hp.diag,abs_one] at h
  exact le_antisymm (bottle_le hp i i) h

theorem bottle_sym (hp : UnitData P) : Sym (bottle P) := by
  have h (i j : ι) : bottle P i j ≤ bottle P j i := by
    obtain ⟨u,v,he⟩ := (bottle_spec P i j).edge
    obtain ⟨n,hn⟩ := (bottle_spec P i j).reach
    rw [he] at hn ⊢
    exact (bottle_spec P j i).best u v ⟨n,Hop.reverse hp hn⟩
  exact fun i j => le_antisymm (h i j) (h j i)

theorem bottle_min (P : ι → ι → ℝ) (i j k : ι) :
    min (bottle P i k) (bottle P k j) ≤ bottle P i j := by
  let t := min (bottle P i k) (bottle P k j)
  obtain ⟨m,hm⟩ := (bottle_spec P i k).reach.down (min_le_left _ (bottle P k j))
  obtain ⟨n,hn⟩ := (bottle_spec P k j).reach.down (min_le_right (bottle P i k) _)
  have h : Reach P t i j := ⟨m+n,hm.cat hn⟩
  have ht : ∃ u v, t = |P u v| := by
    rcases le_total (bottle P i k) (bottle P k j) with he|he
    · unfold t;rw [min_eq_left he];exact (bottle_spec P i k).edge
    unfold t;rw [min_eq_right he];exact (bottle_spec P k j).edge
  obtain ⟨u,v,he⟩ := ht
  change t ≤ _
  rw [he] at h ⊢
  exact (bottle_spec P i j).best u v h

def depth (ι : Type) [Fintype ι] := Nat.clog 2 (Fintype.card ι)

theorem bottle_close (hp : UnitData P) (a : ApproxAngles P η) (i j : ι) :
    bottle P i j ≤ |P i j| + (depth ι)*η :=
  a.bisect _ (Hop.pad hp (bottle_le hp i j)
    ((bottle_spec P i j).reach.short hp (bottle_le hp i j)) (Nat.le_pow_clog (by decide) _))

end Lloyd.Joint
#print axioms Lloyd.Joint.bottle_close
#print axioms Lloyd.Joint.bottle_min
