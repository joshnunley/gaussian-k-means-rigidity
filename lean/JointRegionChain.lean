import JointExponential
import JointRegion
open Real
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} {P : ι → ι → ℝ} {z : ι → ℝ} {e r h A : ℝ}

/-- Robust approximation by a feasible Gram and a dominating lower
target. The budget loss e is in each entry and each coordinate. -/
def NearRegion (P : ι → ι → ℝ) (z : ι → ℝ) (e : ℝ) : Prop :=
  ∃ Q y, Region Q y ∧ (∀ i j, |Q i j - P i j| ≤ e) ∧ (∀ i, z i - y i ≤ e)

theorem NearRegion.blocks (a : NearRegion P z e) (he : 0 < e) :
    ∃ l N, ∃ R S : ℕ → ι → Space l, Blocks R S N ∧
    (∀ i j, |gram R N i j - P i j| ≤ 2*e) ∧
    (∀ i, z i - gain R S N i ≤ 2*e) := by
  obtain ⟨Q,y,hy,hg,hz⟩ := a
  obtain ⟨l,N,R,S,hb,hg',hz'⟩ := hy e he
  refine ⟨l,N,R,S,hb,fun i j => ?_,fun i => by linarith only [hz i,hz' i]⟩
  linarith only [abs_sub_le (gram R N i j) (Q i j) (P i j),hg i j,hg' i j]

def price (r : ℝ) := D 0 * r / 2048

theorem price_pos (hr : 0 < r) : 0 < price r := by
  have hp := D_zero_pos
  unfold price
  positivity

def allowance (r h : ℝ) := min (price r * h^2) (min (h^2/8) r)

theorem allowance_pos (hr : 0 < r) (hh : 0 < h) : 0 < allowance r h := by
  have hp := price_pos hr
  unfold allowance
  positivity

variable [Fintype ι]

/-- The exclusion only needs approximate region membership and a
finite list. The index map f may repeat vertices. -/
theorem NearRegion.chain (a : NearRegion P z (allowance r h))
    (hr : 0 < r) (hr' : r ≤ 1/4) (sc : ChainScale (1-r) A)
    (hh : 0 < h) (hu : h ≤ 1/2) (hs : h ≤ r^2/256)
    (hz : ∀ i, M - z i ≤ price r*h^2)
    (f : ℕ → ι) (m : ℕ)
    (hedge : ∀ k < m, 2 - 2*P (f k) (f (k+1)) ≤ (h/2)^2)
    (hend : P (f 0) (f m) ≤ 1-32*r) :
    exp ((r * log 2 / (16*A))/h) ≤ m := by
  obtain ⟨l,N,R,S,hb,hg,hy⟩ := a.blocks (allowance_pos hr hh)
  have he : allowance r h ≤ price r*h^2 := min_le_left _ _
  have hd : allowance r h ≤ h^2/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hl : allowance r h ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have ht (i : ι) : 64*(M-gain R S N i) ≤ D 0*(r/8*h^2) := by
    have hx := hz i
    have hp := price_pos hr
    unfold price at he hx hp
    linarith only [hx,he,hy i,mul_nonneg hp.le (sq_nonneg h)]
  let g := fun k => f (min k m)
  have hs' : ∀ k, sep R (g k) (g (k+1)) N ≤ h^2 := by
    intro k
    rcases lt_or_ge k m with hkm|hkm
    · unfold g
      rw [min_eq_left hkm.le,min_eq_left (Nat.succ_le_of_lt hkm),sep,hb.unit,hb.unit]
      linarith only [hedge k hkm,(abs_le.mp (hg (f k) (f (k+1)))).1,hd,sq_nonneg h]
    unfold g
    rw [min_eq_right hkm,min_eq_right (by omega),sep_self]
    exact sq_nonneg h
  have hend' : gram R N (g 0) (g m) ≤ 1-16*r := by
    simp only [g,min_self,min_eq_left (Nat.zero_le m)]
    linarith only [hend,(abs_le.mp (hg (f 0) (f m))).2,hl,hr]
  simpa only [Nat.sub_zero] using
    hb.exponential hr hr' hh hu hs sc ht hs' (Nat.zero_le m) hend'

end Lloyd.Joint
#print axioms Lloyd.Joint.NearRegion.chain
