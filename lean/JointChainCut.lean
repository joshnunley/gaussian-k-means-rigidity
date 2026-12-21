import JointPayment
open Finset
noncomputable section
namespace Lloyd.Joint

def SqTriangle (d : ℕ → ℕ → ℝ) :=
  ∀ i j k, d i k ≤ 2*(d i j+d j k)

variable {d : ℕ → ℕ → ℝ} {a b : ℕ} {h : ℝ}

/-- If the cheap vertices of a chain are clustered, one of its two
outside segments is long in projection and entirely expensive. -/
theorem chain_cut (hd : SqTriangle d) (hz : ∀ i, d i i = 0)
    (hab : a ≤ b) (hp : 0 < d a b)
    (hs : ∀ i, a ≤ i → i < b → d i (i+1) ≤ d a b / 64)
    (cheap : ℕ → Prop) (hex : ∃ i ∈ Icc a b, cheap i)
    (hclose : ∀ i ∈ Icc a b, ∀ j ∈ Icc a b, cheap i → cheap j → d i j < d a b / 64) :
    ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ t-s < b-a ∧
      d a b / 64 ≤ d s t ∧ ∀ i ∈ Icc s t, ¬cheap i := by
  classical
  let C := (Icc a b).filter cheap
  have he : C.Nonempty := by
    obtain ⟨i,hi,hc⟩ := hex
    exact ⟨i,mem_filter.mpr ⟨hi,hc⟩⟩
  let l := C.min' he
  let r := C.max' he
  have hl : l ∈ C := min'_mem C he
  have hr : r ∈ C := max'_mem C he
  obtain ⟨hli,hlc⟩ := mem_filter.mp hl
  obtain ⟨hri,hrc⟩ := mem_filter.mp hr
  have hlr := hclose _ hli _ hri hlc hrc
  rw [mem_Icc] at hli hri
  by_contra! hf
  have hleft : d a l ≤ d a b / 16 := by
    rcases hli.1.eq_or_lt with e|e
    · rw [←e,hz];linarith
    have hu : d a (l-1) < d a b / 64 := by
      by_contra! hv
      obtain ⟨i,hi,hc⟩ := hf a (l-1) le_rfl (by omega) (by omega) (by omega) hv
      rw [mem_Icc] at hi
      have hm : l ≤ i := min'_le C i (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hc⟩)
      omega
    have hs' := hs (l-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hs'
    linarith only [hd a (l-1) l,hu,hs']
  have hright : d r b ≤ d a b / 16 := by
    rcases hri.2.eq_or_lt with e|e
    · rw [e,hz];linarith
    have hu : d (r+1) b < d a b / 64 := by
      by_contra! hv
      obtain ⟨i,hi,hc⟩ := hf (r+1) b (by omega) (by omega) le_rfl (by omega) hv
      rw [mem_Icc] at hi
      have hm : i ≤ r := le_max' C i (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hc⟩)
      omega
    linarith only [hd r (r+1) b,hs r hri.1 e,hu]
  linarith only [hp,hleft,hright,hlr,hd a l b,hd l r b]

end Lloyd.Joint
#print axioms Lloyd.Joint.chain_cut
