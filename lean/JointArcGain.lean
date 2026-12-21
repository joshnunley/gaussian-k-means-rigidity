import JointArcSlope
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}

def income (N i : ℕ) := √(step N (i+1)) * √(feature N i)

theorem last_step (hi : i+1 = N) : √(step N i) = 1/(N:ℝ) := by
  rw [step_eq (show i < N by omega),hi]
  simp only [left,Nat.sub_self,Nat.cast_zero,mul_zero,zero_add]
  rw [sqrt_div (by norm_num),sqrt_one,sqrt_sq (by positivity)]

theorem gain_cell (hi : i < N) :
    potential (level N (i+1)) - potential (level N i) ≤ income N i +
      (√(step N i) - √(step N (i+1))) * √(3/N) + if N-1=i then 1/(N:ℝ) else 0 := by
  have he : potential (level N (i+1)) - potential (level N i) ≤
      √(step N i) * √(feature N i) :=
    cell_upper (level_nn (by omega) _) (sub_pos.mp (step_pos hi)) (level_le _ _)
  apply he.trans
  have ha := sub_nonneg.mpr (sqrt_le_sqrt (step_anti N i))
  rw [income]
  split
  next h =>
    have hle := K_diff_le (level_nn (show 0 < N by omega) i) (level N (i+1))
    have hk : √(feature N i) ≤ 1 := by
      simpa only [sqrt_one,feature] using sqrt_le_sqrt hle
    have h₁ := mul_le_of_le_one_right (sqrt_nonneg (step N i)) hk
    linarith only [h₁,last_step (show i+1 = N by omega),mul_nonneg ha (sqrt_nonneg (3/(N:ℝ))),
      mul_nonneg (sqrt_nonneg (step N (i+1))) (sqrt_nonneg (feature N i))]
  next h =>
    have hk := sqrt_le_sqrt (feature_le (show i+1 < N by omega))
    linarith only [mul_le_mul_of_nonneg_left hk ha]

theorem first_le (hN : 0 < N) : step N 0 ≤ 2/(N:ℝ) := by
  have hl := left_step hN
  simp only [left,Nat.sub_zero] at hl
  rw [step_eq hN]
  unfold left
  field_simp
  linarith only [hl]

theorem total_gain (hN : 0 < N) :
    M - ∑ i ∈ range N, income N i ≤ 4/(N:ℝ) := by
  have hs := sum_le_sum (s := range N) (fun i hi => gain_cell (mem_range.mp hi))
  rw [sum_range_sub (fun i => potential (level N i)),stop le_rfl,start hN,potential_zero,
      sum_add_distrib,sum_add_distrib,←sum_mul,sum_ite_eq,if_pos (mem_range.mpr
        (show N-1 < N by omega))] at hs
  have ht := sum_range_sub (fun i => √(step N i)) N
  rw [step_stop le_rfl,sqrt_zero,sum_sub_distrib] at ht
  rw [sum_sub_distrib] at hs
  have ha : √(step N 0) * √(3/N) ≤ 3/(N:ℝ) := by
    have he := sqrt_le_sqrt ((first_le hN).trans (show 2/(N:ℝ) ≤ 3/N from
      div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)))
    exact (mul_le_mul_of_nonneg_right he (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  unfold M
  rw [show (4:ℝ)/N = 3/N+1/N by ring]
  linarith only [hs,ha,congrArg (fun t : ℝ => t*√(3/N)) ht]

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.total_gain
