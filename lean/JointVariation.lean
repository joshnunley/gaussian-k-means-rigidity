import JointClip
import JointRatio
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
noncomputable section
namespace Lloyd.Joint

def jump (Y : ℕ → ℝ) (i : ℕ) := |Y (i+1) - Y i|
def radius (Y : ℕ → ℝ) (i : ℕ) := max |Y i| |Y (i+1)|

variable {X U Y r e : ℕ → ℝ} {h : ℝ} {N i : ℕ}

/-- The first cross mass and the total recurrence error pay for
all contraction losses. Extend Y constantly beyond its last step. -/
theorem loss_sum (recurs : ∀ i < N, jump Y (i+1) ≤ r i * jump Y i + e i) :
    ∑ i ∈ range N, (1-r i)*jump Y i ≤ jump Y 0 + ∑ i ∈ range N, e i := by
  have he := sum_le_sum (s := range N) (f := fun i => (1-r i)*jump Y i)
      (g := fun i => e i - (jump Y (i+1) - jump Y i))
      (fun i hi => by linarith only [recurs i (mem_range.mp hi)])
  rw [sum_sub_distrib,sum_range_sub] at he
  linarith only [he,show 0 ≤ jump Y N from abs_nonneg _]

theorem far_jump {y z x b r : ℝ} (hh : 0 < h) (hb : b = max |y| |z|)
    (hm : |z-y| ≤ h) (hg : (x-b)^2 ≤ 4*(1-r)) :
    |z-y| ≤ 4*((1-r)*|z-y|)/h^2 ∨ abs (|z|-x) ≤ 2*h := by
  have hbr : b ≤ |z| + h := by
    rw [hb]
    apply max_le
    · rw [abs_sub_comm] at hm
      linarith only [abs_sub_abs_le_abs_sub y z,hm]
    linarith only [hh]
  have hbl : |z| ≤ b := by rw [hb]; exact le_max_right _ _
  by_cases ha : |x-b| ≤ h
  · right
    have he := abs_le.mp ha
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  left
  have he : h^2 ≤ 4*(1-r) := by
    have hw := pow_le_pow_left₀ hh.le (le_of_not_ge ha) 2
    rw [sq_abs] at hw
    exact hw.trans hg
  apply (le_div_iff₀ (by positivity : 0 < h^2)).mpr
  linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg (z-y))]

/-- A discrete form of the signed clipping law with explicit error.
The diagonal data are required only up to step N. -/
theorem finite_clipping
    (hx0 : X 0 = 0) (hy0 : Y 0 = 0) (hx : Monotone X)
    (hx1 : ∀ i < N, X (i+1) ≤ 1)
    (hb1 : ∀ i < N, radius Y i ≤ 1)
    (hpsd : ∀ i < N, (radius Y i)^2 ≤ X (i+1) * U (i+1))
    (hr : ∀ i < N, SlopeRatio (X (i+1)) (U (i+1)) (radius Y i) (r i))
    (hh : 0 < h) (mesh : ∀ i < N, jump Y i ≤ h)
    (recurs : ∀ i < N, jump Y (i+1) ≤ r i * jump Y i + e i)
    (hi : i ≤ N) :
    abs (Y i - phase (Y N) * min (X i) |Y N|) ≤
      16*h + 24*(jump Y 0 + ∑ k ∈ range N, e k)/h^2 := by
  let c (i : ℕ) := (1-r i)*jump Y i
  let W (j : ℕ) := 4*(∑ i ∈ range (min j N), c i)/h^2
  have hg (i : ℕ) (hi : i < N) := ratio_gap
    (show 0 ≤ X (i+1) by simpa only [hx0] using hx (Nat.zero_le (i+1)))
    (hx1 i hi) (show 0 ≤ radius Y i from (abs_nonneg _).trans (le_max_left _ _))
    (hb1 i hi) (hpsd i hi) (hr i hi)
  have he (i : ℕ) (hi : i < N) : W (i+1) - W i = 4*c i/h^2 := by
    unfold W
    rw [min_eq_left (show i+1 ≤ N from hi),min_eq_left hi.le,sum_range_succ]
    ring
  have hw : Monotone W := by
    apply monotone_nat_of_le_succ
    intro i
    rcases lt_or_ge i N with hl|hl
    · apply sub_nonneg.mp
      rw [he i hl]
      exact div_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (sub_nonneg.mpr (hg i hl).1) (abs_nonneg _))) (sq_nonneg h)
    simp only [W,min_eq_right hl,min_eq_right (hl.trans (Nat.le_succ i)),le_refl]
  have ha : Charged X Y W (2*h) N := by
    refine ⟨hx0,hy0,by simp [W],by positivity,hx,hw,?_,?_⟩
    · exact fun i hi => (mesh i hi).trans (by linarith only [hh])
    intro i hi
    rw [he i hi]
    exact far_jump hh rfl (mesh i hi) (hg i hi).2
  have hs : W N ≤ 4*(jump Y 0 + ∑ k ∈ range N, e k)/h^2 := by
    unfold W
    rw [min_self]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (loss_sum recurs) (by norm_num)) (sq_nonneg h)
  rw [div_eq_mul_inv] at hs ⊢
  linarith only [ha.signed hi,hs]

end Lloyd.Joint
#print axioms Lloyd.Joint.finite_clipping
