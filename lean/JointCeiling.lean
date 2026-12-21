import JointData

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N : ℕ}

def target (R S : ℕ → ι → E) (i : ι) (n : ℕ) :=
  weight (mass R i (n+1)) • S n i

def mismatch (R S : ℕ → ι → E) (i : ι) (n : ℕ) :=
  ‖R (n+1) i - target R S i n‖

def debit (R : ℕ → ι → E) (i : ι) (n : ℕ) :=
  D (mass R i n) * ‖R n i‖^2

def granularity (R : ℕ → ι → E) (i : ι) (n : ℕ) :=
  D 0 * (‖R n i‖^2)^3 / 32

omit [InnerProductSpace ℝ E] in
theorem granularity_nn (R : ℕ → ι → E) (i : ι) (n : ℕ) : 0 ≤ granularity R i n := by
  have h := D_zero_pos
  unfold granularity
  positivity

theorem young_exact {x : ℝ} (hx : |x| < 1) (v w : E) :
    2 * ⟪v,w⟫ + D x * ‖v - weight x • w‖^2 =
      D x * ‖v‖^2 + weight x * ‖w‖^2 := by
  have he := weight_inverse hx
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (weight_nn _)]
  linarith only [congrArg (fun z : ℝ => z * ⟪v,w⟫) he,
    congrArg (fun z : ℝ => z * (weight x * ‖w‖^2)) he]

namespace Blocks
variable (a : Blocks R S N)
include a

theorem young (i : ι) (n : ℕ) :
    2 * ⟪R (n+1) i,S n i⟫ + D 0 * mismatch R S i n ^ 2 ≤
      debit R i (n+1) + weight (mass R i (n+1)) * ‖S n i‖^2 := by
  rcases (a.mass_le i (n+1)).eq_or_lt with h|h
  · simp [debit,mismatch,target,h,weight_one,a.final_zero i _ h]
  have hn := mass_nn R i (n+1)
  have he := young_exact (x := mass R i (n+1))
    (by rwa [abs_of_nonneg hn]) (R (n+1) i) (S n i)
  unfold debit
  rw [← he]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (D_mono le_rfl hn h) (sq_nonneg _))

theorem local_cost (i : ι) {n : ℕ} (hn : n < N) :
    2 * ⟪R (n+1) i,S n i⟫ + D 0 * mismatch R S i n ^ 2 + granularity R i n ≤
      2 * (potential (mass R i (n+1)) - potential (mass R i n)) +
        (debit R i (n+1) - debit R i n) := by
  have hm := mass_mono R i (Nat.le_succ n)
  have ha := area_cost (mass_nn R i n) hm (a.mass_le i _)
  have hb := weighted_area (mass_nn R i n) hm (a.mass_le i _)
  rw [mass_step] at ha
  rw [← a.energy i hn] at hb
  have he := a.young i n
  unfold granularity debit at *
  linarith only [ha,hb,he]

/-- The exact leading ceiling, with explicit simultaneous control of
initial mass, misalignment and the sum of cubed mass increments. -/
theorem deficit (i : ι) :
    D 0 * ‖R 0 i‖^2 + D 0 * (∑ n ∈ range N, mismatch R S i n ^ 2) +
      (∑ n ∈ range N, granularity R i n) ≤ 2 * (M - gain R S N i) := by
  have he := sum_le_sum (s := range N) fun n hn => a.local_cost i (mem_range.mp hn)
  simp only [sum_add_distrib,←mul_sum,sum_range_sub (fun n => potential (mass R i n)),
    sum_range_sub (debit R i),mass_zero,a.unit,potential_zero] at he
  have hz : debit R i N = 0 := by simp [debit,a.pad N le_rfl]
  have ht : debit R i 0 = D 0 * ‖R 0 i‖^2 := by rw [debit,mass_zero]
  rw [hz,ht] at he
  unfold M gain
  linarith only [he]

theorem ceiling (i : ι) : gain R S N i ≤ M := by
  have hp := D_zero_pos.le
  linarith only [a.deficit i,mul_nonneg hp (sq_nonneg ‖R 0 i‖),
    mul_nonneg hp (sum_nonneg (s := range N) fun n _ => sq_nonneg (mismatch R S i n)),
    sum_nonneg (s := range N) fun n _ => granularity_nn R i n]

theorem first_cost (i : ι) : D 0 * ‖R 0 i‖^2 ≤ 2*(M - gain R S N i) := by
  linarith only [a.deficit i,
    mul_nonneg D_zero_pos.le (sum_nonneg (s := range N) fun n _ => sq_nonneg (mismatch R S i n)),
    sum_nonneg (s := range N) fun n _ => granularity_nn R i n]

theorem mismatch_cost (i : ι) :
    D 0 * (∑ n ∈ range N, mismatch R S i n ^ 2) ≤ 2*(M - gain R S N i) := by
  linarith only [a.deficit i,mul_nonneg D_zero_pos.le (sq_nonneg ‖R 0 i‖),
    sum_nonneg (s := range N) fun n _ => granularity_nn R i n]

theorem mesh_cost (i : ι) {n : ℕ} (hn : n < N) :
    granularity R i n ≤ 2*(M - gain R S N i) := by
  apply (single_le_sum (fun k _ => granularity_nn R i k) (mem_range.mpr hn)).trans
  linarith only [a.deficit i,mul_nonneg D_zero_pos.le (sq_nonneg ‖R 0 i‖),
    mul_nonneg D_zero_pos.le (sum_nonneg (s := range N) fun k _ => sq_nonneg (mismatch R S i k))]

end Blocks
end Lloyd.Joint
#print axioms Lloyd.Joint.Blocks.deficit
#print axioms Lloyd.Joint.Blocks.ceiling
