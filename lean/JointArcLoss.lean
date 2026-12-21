import JointArcRatio
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}

variable {x y t u r : ℝ}

theorem loss_step (hxy : x ≤ y) (hy : y < 1) (ht : 0 ≤ t) (ht' : t ≤ x)
    (hu : t ≤ u) (hu' : u ≤ y) (hr : 1 ≤ r) (he : 1-x = r^2*(1-y)) :
    (K y-K (y-u)) - (K x-K (x-t)) ≤ slopeK x * (r*u-t) := by
  have h₁ := loss_ratio hxy hy ht ht' hr he
  have h₂ := kernel_upper (sub_nonneg.mpr hu') (sub_le_sub_left hu y)
    (show y-t < 1 by linarith)
  have h₃ := (shifted hxy hy ht ht' hr he).trans
    (mul_le_mul_of_nonneg_left
      (slopeK_mono (sub_nonneg.mpr ht') (sub_le_self _ ht) (hxy.trans_lt hy))
      (zero_le_one.trans hr))
  have h₄ := kernel_upper (sub_nonneg.mpr ht') (sub_le_self _ ht) (hxy.trans_lt hy)
  rw [sub_sub_sub_cancel_left] at h₂
  rw [sub_sub_cancel] at h₄
  linarith only [h₁,h₂.trans (mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hu)),
    mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hr)]

theorem weighted_loss (hi : i+1 < N) (ht : 0 ≤ t) (ht' : t ≤ level N i)
    (hu : t ≤ u) (hu' : u ≤ level N (i+1)) :
    scale N i * ((K (level N (i+1))-K (level N (i+1)-u)) -
      (K (level N i)-K (level N i-t))) ≤ (u-t) + u/left N (i+1) := by
  have hi' : i < N := by omega
  have hr := left_pos hi
  have hp : 0 < left N (i+1) := by linarith
  have h₁ := loss_step (sub_pos.mp (step_pos hi')).le (level_lt hi) ht ht' hu hu'
    (show 1 ≤ 1+1/left N (i+1) by simpa only [le_add_iff_nonneg_right] using
      (show 0 ≤ 1/left N (i+1) by positivity)) (ratio_step hi)
  rw [show (1+1/left N (i+1))*u-t = u-t+u/left N (i+1) by ring] at h₁
  have hn := ht.trans hu
  refine (mul_le_mul_of_nonneg_left h₁ (scale_nn hi')).trans ?_
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (add_nonneg (sub_nonneg.mpr hu) (by positivity)) (slope_scale hi')

/-- Deficit T at a cumulative mass x for an entry of the path Gram. -/
def gap (N : ℕ) (q : ℕ → ℝ) (i : ℕ) := level N i - q i

structure Evolution (N : ℕ) (q : ℕ → ℝ) : Prop where
  zero : q 0 = 0
  nn : ∀ i ≤ N, 0 ≤ q i
  mono : ∀ i < N, gap N q i ≤ gap N q (i+1)
  recurs : ∀ i, i+1 < N → q (i+2) - q (i+1) = scale N i * (K (q (i+1)) - K (q i))

namespace Evolution
variable {q : ℕ → ℝ} (a : Evolution N q)
include a

theorem start_gap (hN : 0 < N) : gap N q 0 = 0 := by rw [gap,start hN,a.zero,sub_zero]

theorem lower (hN : 0 < N) (hi : i ≤ N) : 0 ≤ gap N q i := by
  induction i with
  | zero => exact (a.start_gap hN).ge
  | succ k ih => exact (ih (Nat.le_of_succ_le hi)).trans (a.mono k hi)

theorem diff (hi : i+1 < N) :
    gap N q (i+2) - gap N q (i+1) ≤
      gap N q (i+1) - gap N q i + gap N q (i+1) / left N (i+1) := by
  have h := weighted_loss hi (a.lower (by omega) (show i ≤ N by omega))
    (sub_le_self _ (a.nn i (by omega))) (a.mono _ (by omega)) (sub_le_self _ (a.nn _ hi.le))
  refine le_trans ?_ h
  simp only [gap,sub_sub_cancel]
  have he := scale_step (show i < N by omega)
  unfold step feature at he
  linarith only [he,a.recurs i hi]

end Evolution
end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.Evolution.diff
