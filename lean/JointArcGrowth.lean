import JointArcLoss
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}

variable {u d f s t : ℝ}

theorem energy_scale (hs : 1 ≤ s) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    u + (1+s)*(d+u/s^2) ≤ (2/s+1)*(u+s*d) := by
  have hp : 0 < s := by linarith
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hs) hu,mul_nonneg (sq_nonneg s) hd]

theorem energy_dec (hs : 1 ≤ s) (ht : 0 ≤ t) (hst : s^2 = t^2+1)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (hf : 0 ≤ f) (he : f ≤ d+u/s^2) :
    exp (4*t) * (u+f+t*f) ≤ exp (4*s) * (u+s*d) := by
  have hp : 0 < s := by linarith
  have hts : t ≤ s := by nlinarith
  have h₁ : u+f+t*f ≤ u+(1+s)*(d+u/s^2) := by
    have h := mul_le_mul (show 1+t ≤ 1+s by linarith) he hf (by linarith)
    linarith only [h]
  have h₂ : 2/s ≤ 4*(s-t) := by
    rw [div_le_iff₀ hp]
    linarith only [hst,sq_nonneg (s-t)]
  have h₃ := (add_le_add_left h₂ 1).trans (add_one_le_exp (4*(s-t)))
  have hh := (h₁.trans (energy_scale hs hu hd)).trans
    (mul_le_mul_of_nonneg_right h₃ (show 0 ≤ u+s*d by positivity))
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
  rw [←mul_assoc,←exp_add,show 4*t+4*(s-t) = 4*s by ring]

def energy (N : ℕ) (q : ℕ → ℝ) (i : ℕ) :=
  exp (4*√(left N (i+1))) * (gap N q (i+1) +
    √(left N (i+1))*(gap N q (i+1)-gap N q i))

namespace Evolution
variable {q : ℕ → ℝ} (a : Evolution N q)
include a

theorem dec (hi : i+1 < N) : energy N q (i+1) ≤ energy N q i := by
  have h := energy_dec (one_le_sqrt.mpr (left_pos hi)) (sqrt_nonneg (left N (i+2)))
    (by rw [sq_sqrt (left_nn _ _),sq_sqrt (left_nn _ _),left_step hi])
    (a.lower (by omega) hi.le) (sub_nonneg.mpr (a.mono i (by omega)))
    (sub_nonneg.mpr (a.mono _ hi)) (by rw [sq_sqrt (left_nn _ _)];exact a.diff hi)
  rw [add_sub_cancel] at h
  exact h

theorem start_energy (hN : 0 < N) : energy N q 0 ≤ exp (5*√N)*gap N q 1 := by
  have hu := a.lower hN (show 1 ≤ N by omega)
  have hv : √(left N 1) ≤ √N := sqrt_le_sqrt (by unfold left;exact_mod_cast Nat.sub_le _ _)
  have he : 1+√(left N 1) ≤ exp (√N) := by linarith only [hv,add_one_le_exp (√N)]
  rw [energy,a.start_gap hN,sub_zero,←one_add_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu
  refine (mul_le_mul (exp_le_exp.mpr (by linarith : 4*√(left N 1) ≤ 4*√N)) he
    (by positivity) (exp_pos _).le).trans ?_
  rw [←exp_add,show 4*√N+√N = 5*√N by ring]

theorem terminal (hN : 0 < N) : 1-q N ≤ exp (5*√N)*gap N q 1 := by
  have h (i : ℕ) (hi : i < N) : energy N q i ≤ energy N q 0 := by
    induction i with
    | zero => exact le_rfl
    | succ k ih => exact (a.dec hi).trans (ih (by omega))
  have he := (h (N-1) (by omega)).trans (a.start_energy hN)
  rw [energy,show N-1+1 = N by omega,show left N N = 0 by simp [left],
    sqrt_zero,mul_zero,exp_zero,one_mul,zero_mul,add_zero,gap,stop le_rfl] at he
  exact he

end Evolution
end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.Evolution.terminal
