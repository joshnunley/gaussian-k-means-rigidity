import JointCell
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}

/-- The number of remaining blocks after i steps and the
cumulative mass at this stage of the quadratic schedule. -/
def left (N i : ℕ) : ℝ := (N-i : ℕ)
def level (N i : ℕ) : ℝ := 1 - (left N i / N)^2
def step (N i : ℕ) : ℝ := level N (i+1) - level N i
def feature (N i : ℕ) := K (level N (i+1)) - K (level N i)
def scale (N i : ℕ) := step N (i+1) / feature N i

theorem left_nn (N i : ℕ) : 0 ≤ left N i := Nat.cast_nonneg _
theorem left_pos (hi : i < N) : 1 ≤ left N i := by
  unfold left; exact_mod_cast Nat.sub_pos_of_lt hi

theorem left_step (hi : i < N) : left N i = left N (i+1) + 1 := by
  unfold left
  exact_mod_cast (show N-i = N-(i+1)+1 by omega)

theorem start (hN : 0 < N) : level N 0 = 0 := by
  simp [level,left,div_self (show (N:ℝ) ≠ 0 by positivity)]

theorem stop (hi : N ≤ i) : level N i = 1 := by
  simp [level,left,Nat.sub_eq_zero_of_le hi]

theorem step_stop (hi : N ≤ i) : step N i = 0 := by
  rw [step,stop hi,stop (by omega : N ≤ i+1),sub_self]

theorem level_le (N i : ℕ) : level N i ≤ 1 := sub_le_self _ (sq_nonneg _)

theorem level_lt (hi : i < N) : level N i < 1 := by
  have hN : 0 < N := by omega
  have hl : 0 < left N i := lt_of_lt_of_le zero_lt_one (left_pos hi)
  exact sub_lt_self _ (by positivity)

theorem step_eq (hi : i < N) :
    step N i = (2*left N (i+1)+1)/(N:ℝ)^2 := by
  unfold step level
  rw [left_step hi]
  ring

theorem step_pos (hi : i < N) : 0 < step N i := by
  have hN : 0 < N := by omega
  rw [step_eq hi]
  have hl := left_nn N (i+1)
  positivity

theorem step_nn (N i : ℕ) : 0 ≤ step N i := by
  rcases lt_or_ge i N with hi|hi
  · exact (step_pos hi).le
  rw [step_stop hi]

theorem level_nn (hN : 0 < N) (i : ℕ) : 0 ≤ level N i := by
  have hm : Monotone (level N) := monotone_nat_of_le_succ
    (fun k => sub_nonneg.mp (step_nn N k))
  rw [←start hN]
  exact hm (Nat.zero_le _)

theorem step_anti (N i : ℕ) : step N (i+1) ≤ step N i := by
  rcases lt_or_ge (i+1) N with h|h
  · rw [step_eq h,step_eq (show i < N by omega),left_step h]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [step_stop h]
  exact step_nn _ _

theorem feature_pos (hi : i < N) : 0 < feature N i :=
  sub_pos.mpr (K_lt (level_nn (by omega) _) (sub_pos.mp (step_pos hi)) (level_le _ _))

theorem scale_nn (hi : i < N) : 0 ≤ scale N i :=
  div_nonneg (step_nn _ _) (feature_pos hi).le

theorem scale_step (hi : i < N) : scale N i * feature N i = step N (i+1) :=
  div_mul_cancel₀ _ (feature_pos hi).ne'

theorem scale_stop (hi : N ≤ i+1) : scale N i = 0 := by
  rw [scale,step_stop hi,zero_div]

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.scale_step
