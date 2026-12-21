import JointNetPairs
open MeasureTheory Real Finset Filter Topology
noncomputable section
namespace Lloyd.Joint
namespace Cover
variable {E Ω : Type} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set E}
    {X : Ω → E → ℝ} {d i : ℕ} {r L : ℝ}

def rad (r : ℝ) (i : ℕ) := r * (1/2:ℝ)^i
def scale (L : ℝ) (i : ℕ) := 4*(L+i)
def cost (r L : ℝ) (i : ℕ) := 24 * rad r i * (L+i+1)

theorem rad_pos (hr : 0 < r) (i : ℕ) : 0 < rad r i := by unfold rad;positivity
theorem rad_zero (r : ℝ) : rad r 0 = r := by simp [rad]
theorem rad_step (r : ℝ) (i : ℕ) : rad r (i+1) = rad r i / 2 := by
  rw [rad,rad,pow_succ];ring
theorem rad_le (hr : 0 < r) (i : ℕ) : rad r i ≤ r :=
  mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem rad_lim (r : ℝ) : Tendsto (rad r) atTop (𝓝 0) := by
  unfold rad
  simpa only [mul_zero] using (tendsto_const_nhds (x := r)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

theorem cost_step (r L : ℝ) (i : ℕ) :
    cost r L i - cost r L (i+1) = 3*rad r i*scale L i := by
  rw [cost,cost,scale,rad_step,Nat.cast_succ]
  ring

theorem size_at (hl : 3/r ≤ exp (L^2)) (i : ℕ) :
    3 / rad r i ≤ exp (L^2+i) := by
  induction i with
  | zero => rwa [rad_zero,Nat.cast_zero,add_zero]
  | succ i ih =>
    rw [rad_step,div_div_eq_mul_div,Nat.cast_succ,←add_assoc,exp_add]
    have ht : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have he := mul_le_mul ih ht (by norm_num) (exp_pos _).le
    rwa [div_mul_eq_mul_div] at he

theorem card_at (hr : 0 < r) (hl : 3/r ≤ exp (L^2))
    {S : Finset E} (a : Net A (rad r i) d S) :
    (S.card:ℝ) ≤ exp ((d:ℝ)*(L^2+i)) := by
  rw [exp_nat_mul]
  exact a.size.trans (pow_le_pow_left₀ (div_nonneg (by norm_num) (rad_pos hr i).le)
    (size_at hl i) d)

theorem expense (hd : 0 < d) (hL : 1 ≤ L) (i : ℕ) :
    (d:ℝ)*(L^2+i) + d*(L^2+(i+1)) + -(scale L i)^2*d/2 ≤ -L^2*d - i := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hj : 1+3*(i:ℝ) ≤ 5*L^2+16*L*i+8*(i:ℝ)^2 := by
    have hi := Nat.cast_nonneg (α := ℝ) i
    nlinarith
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg i)]

end Cover
end Lloyd.Joint
#print axioms Lloyd.Joint.Cover.expense
