import JointCeiling
import JointRiemannLoss

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N : ℕ}

/-- Global charges with no band cutoff. The mass weight on the first
term gives control of squared steps on every interior band. -/
def charge (R S : ℕ → ι → E) (i : ι) (n : ℕ) : ℝ :=
  mass R i (n+1) * (‖R n i‖^2)^2 +
    (‖R n i‖^2 - ‖target R S i n‖^2) + mismatch R S i n ^ 2

namespace Blocks
variable (a : Blocks R S N)
include a

theorem target_sq (i : ι) {n : ℕ} (hn : n < N) :
    ‖target R S i n‖^2 = weight (mass R i (n+1)) ^ 2 *
      (K (mass R i (n+1)) - K (mass R i n)) := by
  rw [target,norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_nn _),mul_pow,a.energy i hn]

theorem energy_loss (i : ι) {n : ℕ} (hn : n < N) :
    0 ≤ ‖R n i‖^2 - ‖target R S i n‖^2 := by
  rw [a.target_sq i hn,← mass_step]
  exact sub_nonneg.mpr (scaled_energy (mass_nn R i n) (mass_mono R i (Nat.le_succ n))
    (a.mass_le i _))

theorem charge_parts (i : ι) {n : ℕ} (hn : n < N) :
    mass R i (n+1) * (‖R n i‖^2)^2 ≤ charge R S i n ∧
    ‖R n i‖^2 - ‖target R S i n‖^2 ≤ charge R S i n ∧
    mismatch R S i n ^ 2 ≤ charge R S i n := by
  have hx := mul_nonneg (mass_nn R i (n+1)) (sq_nonneg (‖R n i‖^2))
  have hy := a.energy_loss i hn
  have hz := sq_nonneg (mismatch R S i n)
  unfold charge
  constructor
  · linarith only [hy,hz]
  constructor
  · linarith only [hx,hz]
  linarith only [hx,hy]

theorem charge_nn (i : ι) {n : ℕ} (hn : n < N) :
    0 ≤ charge R S i n := (sq_nonneg _).trans (a.charge_parts i hn).2.2

theorem charge_step (i : ι) {n : ℕ} (hn : n < N) :
    2 * ⟪R (n+1) i,S n i⟫ + D 0 * charge R S i n / 32 ≤
      2 * (potential (mass R i (n+1)) - potential (mass R i n)) +
        (debit R i (n+1) - debit R i n) := by
  have hm := mass_mono R i (Nat.le_succ n)
  have ha := left_loss (mass_nn R i n) hm (a.mass_le i _)
  have hb := right_loss (mass_nn R i n) hm (a.mass_le i _)
  rw [mass_step] at ha
  rw [mass_step,← a.target_sq i hn,← a.energy i hn] at hb
  have he := a.young i n
  have hc := mul_nonneg D_zero_pos.le (a.energy_loss i hn)
  have hd := mul_nonneg D_zero_pos.le (sq_nonneg (mismatch R S i n))
  unfold charge debit at *
  linarith only [ha,hb,he,hc,hd]

theorem charge_sum (i : ι) :
    D 0 * ∑ n ∈ range N, charge R S i n ≤ 64 * (M - gain R S N i) := by
  have he := sum_le_sum (s := range N) fun n hn => a.charge_step i (mem_range.mp hn)
  simp only [sum_add_distrib,←sum_div,←mul_sum,sum_range_sub (fun n => potential (mass R i n)),
    sum_range_sub (debit R i),mass_zero,a.unit,potential_zero] at he
  have hz : debit R i N = 0 := by simp [debit,a.pad N le_rfl]
  have ht : debit R i 0 = D 0 * ‖R 0 i‖^2 := by rw [debit,mass_zero]
  rw [hz,ht] at he
  unfold M gain
  linarith only [he,mul_nonneg D_zero_pos.le (sq_nonneg ‖R 0 i‖)]

theorem mass_jump (i : ι) {n : ℕ} (hn : n < N) :
    D 0 * mass R i (n+1) * (‖R n i‖^2)^2 ≤ 64 * (M - gain R S N i) := by
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left ((a.charge_parts i hn).1.trans
    (single_le_sum (f := charge R S i) (fun _ hk => a.charge_nn i (mem_range.mp hk))
      (mem_range.mpr hn))) D_zero_pos.le) (a.charge_sum i)

end Blocks
end Lloyd.Joint
#print axioms Lloyd.Joint.Blocks.charge_sum
#print axioms Lloyd.Joint.Blocks.mass_jump
