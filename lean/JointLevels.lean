import JointForm

open Finset Function
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {G P : ι → ι → ℝ} {i j k : ι} {r s t : ℝ}

def phase (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem phase_sq (x : ℝ) : phase x * phase x = 1 := by
  unfold phase;split <;> norm_num

theorem phase_abs (x : ℝ) : phase x * |x| = x := by
  unfold phase
  split
  next h => rw [abs_of_neg h];ring
  next h => rw [abs_of_nonneg (le_of_not_gt h),one_mul]

theorem abs_phase (x : ℝ) : |phase x| = 1 := by
  unfold phase;split <;> norm_num

structure UnitData (P : ι → ι → ℝ) : Prop where
  sym : Sym P
  diag : ∀ i, P i i = 1
  bound : ∀ i j, |P i j| ≤ 1

/-- Slices whose diagonal masses run over every level. The clipping
law is oriented, so by symmetry it applies at either end of a pair. -/
def Slices (P : ι → ι → ℝ) :=
  ∀ i r, 0 < r → r ≤ 1 → ∃ G : ι → ι → ℝ,
    Sym G ∧ PSD G ∧ G i i = r ∧
    ∀ j k, G j k = phase (P j k) * min (G j j) |P j k|

def Hierarchy (P : ι → ι → ℝ) :=
  ∃ σ : ι → ℝ, (∀ i, σ i * σ i = 1) ∧
    (∀ i j, σ i * σ j * P i j = |P i j|) ∧
    (∀ i j k, min |P i k| |P k j| ≤ |P i j|)

def Coherent (P : ι → ι → ℝ) :=
  ∀ i j k, 0 < |P i k| → 0 < |P k j| →
    min |P i k| |P k j| ≤ |P i j| ∧
      phase (P i j) = phase (P i k)*phase (P k j)

omit [Fintype ι] in
theorem phase_pos {x y : ℝ} (hy : 0 < y) (hs : |s| = 1)
    (he : phase x * t = s*y) (ht : 0 ≤ t) :
    t = y ∧ phase x = s := by
  have hh := congrArg abs he
  rw [abs_mul,abs_mul,abs_phase,hs,abs_of_nonneg ht,abs_of_pos hy,one_mul,one_mul] at hh
  exact ⟨hh,mul_right_cancel₀ hy.ne' (hh ▸ he : phase x * y = s*y)⟩

theorem slice_at (hp : UnitData P) (h : Slices P) (hr : 0 < r)
    (hi : r < |P i k|) (hj : r < |P k j|) :
    r ≤ |P i j| ∧ phase (P i j) = phase (P i k)*phase (P k j) := by
  classical
  obtain ⟨G,hg,hs,hk,hc⟩ := h k r hr (hi.le.trans (hp.bound i k))
  have hki : G i k = phase (P i k)*r := by
    rw [hg i k,hc k i,hp.sym k i,hk,min_eq_left hi.le]
  have hkj : G k j = phase (P k j)*r := by
    rw [hc k j,hk,min_eq_left hj.le]
  have hii : G i i = r := by
    have hv := hc i k
    rw [hki] at hv
    have hn : phase (P i k) ≠ 0 := by
      intro hz
      have he := phase_sq (P i k)
      rw [hz,zero_mul] at he
      exact zero_ne_one he
    have hh := mul_left_cancel₀ hn hv
    rcases le_total (G i i) |P i k| with h₁|h₁
    · rw [min_eq_left h₁] at hh
      exact hh.symm
    rw [min_eq_right h₁] at hh
    exact (hi.ne hh).elim
  have he := coincide hg hs hii hk hki (phase_sq _) j
  rw [hc i j,hii,hkj,←mul_assoc] at he
  obtain ⟨hh,hphase⟩ := phase_pos hr (by rw [abs_mul,abs_phase,abs_phase,one_mul]) he
    (le_min hr.le (abs_nonneg _))
  exact ⟨hh.symm.trans_le (min_le_right _ _),hphase⟩

theorem slice_coherence (hp : UnitData P) (h : Slices P) : Coherent P := by
  intro i j k hi hj
  have aux (r : ℝ) (hr : 0 < r) (hs : r < min |P i k| |P k j|) :=
    slice_at hp h hr (hs.trans_le (min_le_left _ _)) (hs.trans_le (min_le_right _ _))
  constructor
  · by_contra! hz
    obtain ⟨r,hr,h₁⟩ := exists_between hz
    exact hr.not_ge (aux r ((abs_nonneg _).trans_lt hr) h₁).1
  obtain ⟨r,hr,h₁⟩ := exists_between (lt_min hi hj)
  exact (aux r hr h₁).2

end Lloyd.Joint
#print axioms Lloyd.Joint.slice_coherence

