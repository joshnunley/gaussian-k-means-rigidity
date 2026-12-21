import JointAngles

open Real
noncomputable section
namespace Lloyd.Joint

def diffSign (x y : ℝ) := (1-phase x*phase y)/2

theorem diffSign_eq (x y : ℝ) : diffSign x y = 0 ∨ diffSign x y = 1 := by
  unfold diffSign phase
  split_ifs <;> norm_num

theorem diffSign_self (x : ℝ) : diffSign x x = 0 := by
  rw [diffSign,phase_sq];ring

theorem diffSign_neg {x : ℝ} (hx : x ≠ 0) : diffSign x (-x) = 1 := by
  unfold diffSign phase
  split_ifs <;> first | norm_num; done | exfalso; apply hx;linarith

theorem diffSign_between {x y z a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : c*y = a*x+b*z) :
    diffSign x z = diffSign x y + diffSign y z := by
  have hn : x < 0 → z < 0 → y < 0 := fun hx hz =>
    neg_of_mul_neg_right (he.trans_lt (add_neg (mul_neg_of_pos_of_neg ha hx)
      (mul_neg_of_pos_of_neg hb hz))) hc.le
  have hp : 0 ≤ x → 0 ≤ z → 0 ≤ y := fun hx hz =>
    nonneg_of_mul_nonneg_right ((add_nonneg (mul_nonneg ha.le hx)
      (mul_nonneg hb.le hz)).trans he.ge) hc
  unfold diffSign phase
  split_ifs <;> first | norm_num;done | grind

def rotateCoord (p q θ : ℝ) := cos θ*p + sin θ*q

theorem rotate_zero (p q : ℝ) : rotateCoord p q 0 = p := by simp [rotateCoord]
theorem rotate_pi (p q : ℝ) : rotateCoord p q π = -p := by simp [rotateCoord]

theorem angle_sum {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v ≤ π)
    {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    diffSign p (rotateCoord p q (u+v)) =
      diffSign p (rotateCoord p q u) +
      diffSign (rotateCoord p q u) (rotateCoord p q (u+v)) := by
  rcases hu.eq_or_lt with h|hu
  · rw [←h,zero_add,rotate_zero,diffSign_self,zero_add]
  rcases hv.eq_or_lt with h|hv
  · rw [←h,add_zero,diffSign_self,add_zero]
  rcases hs.eq_or_lt with h|hs
  · rw [h,rotate_pi,diffSign_neg hp]
    unfold diffSign phase
    split_ifs <;> first | norm_num;done | exfalso;apply hp;linarith
  apply diffSign_between (sin_pos_of_pos_of_lt_pi hv (by linarith))
    (sin_pos_of_pos_of_lt_pi hu (by linarith)) (sin_pos_of_pos_of_lt_pi (by positivity) hs)
  simp only [rotateCoord,sin_add,cos_add]
  linarith only [congrArg (fun y : ℝ => y * sin v * p) (sin_sq_add_cos_sq u)]

end Lloyd.Joint
#print axioms Lloyd.Joint.angle_sum
