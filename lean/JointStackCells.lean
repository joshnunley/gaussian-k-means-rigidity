import JointInputSignal
import JointData
/-! One coordinate block for each step: the block projections form a schedule, and stacked
output increments read the partial Gram matrices. -/
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Stack
open Access (inputs Input Schedule)
variable {ι : Type} {N r : ℕ}

/-- Step and inner coordinate of a stacked coordinate. -/
def blk (s : Fin (N*r)) : Fin N := (finProdFinEquiv.symm s).1
def sub (s : Fin (N*r)) : Fin r := (finProdFinEquiv.symm s).2

theorem sum_cells (f : Fin N → Fin r → ℝ) :
    ∑ s : Fin (N*r), f (blk s) (sub s) = ∑ j, ∑ c, f j c := by
  rw [←Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv.symm (fun z : Fin N × Fin r => f z.1 z.2)

/-- One step of a stacked vector, zero past the end. -/
def lane (y : Fin (N*r) → ℝ) (j : ℕ) (c : Fin r) : ℝ :=
  if h : j < N then y (finProdFinEquiv (⟨j,h⟩,c)) else 0

theorem lane_sum (g : Fin (N*r) → ℝ) (j : ℕ) :
    ∑ s, (if (blk s).1 = j then g s else 0) = ∑ c, lane g j c := by
  have he : ∑ s, (if (blk s).1 = j then g s else 0) =
      ∑ i : Fin N, ∑ c, if i.1 = j then g (finProdFinEquiv (i,c)) else 0 := by
    rw [←sum_cells]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : finProdFinEquiv (blk s,sub s) = s := finProdFinEquiv.apply_symm_apply s
    rw [this]
  rw [he]
  by_cases h : j < N
  · rw [Finset.sum_eq_single ⟨j,h⟩]
    · simp only [lane,h,if_true,dite_true]
    · intro b _ hb
      have : b.1 ≠ j := fun e => hb (Fin.ext e)
      simp only [this,if_false,Finset.sum_const_zero]
    · exact fun e => absurd (Finset.mem_univ _) e
  · simp only [lane,h,dite_false,Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => ?_
    exact if_neg (fun e : i.1 = j => h (e ▸ i.2))

theorem lane_mul (y : Fin (N*r) → ℝ) (f : Fin r → ℝ) (j : ℕ) (c : Fin r) :
    lane (fun s => y s*f (sub s)) j c = lane y j c*f c := by
  unfold lane
  split_ifs with h
  · simp [sub]
  · rw [zero_mul]

/-- Projection on the coordinates of the first steps. -/
def cov (N r j : ℕ) : Matrix (Fin (N*r)) (Fin (N*r)) ℝ :=
  diagonal fun s => if (blk s).1 < j then 1 else 0

theorem cov_step (j : ℕ) : cov N r (j+1) - cov N r j =
    diagonal fun s => if (blk s).1 = j then 1 else 0 := by
  rw [cov,cov,diagonal_sub]
  congr 1
  funext s
  rcases lt_trichotomy (blk s).1 j with h|h|h
  · simp [h,h.ne,h.trans (Nat.lt_succ_self j)]
  · simp [h]
  · have h1 : ¬(blk s).1 < j+1 := by omega
    simp [h1,h.ne',not_lt.mpr h.le]

theorem cov_mono (j : ℕ) : (cov N r (j+1) - cov N r j).PosSemidef := by
  rw [cov_step]
  exact PosSemidef.diagonal fun s => by dsimp only [Pi.zero_apply];split_ifs <;> norm_num

theorem cov_schedule : Schedule N (cov N r) := by
  refine ⟨?_,?_,fun j _ => cov_mono j⟩
  · simp [cov]
  · rw [cov,←diagonal_one]
    congr 1
    funext s
    rw [if_pos (blk s).2]

/-- All output increments of one label in one vector. -/
def stack (R : ℕ → ι → Space r) (a : ι) (s : Fin (N*r)) : ℝ := R (blk s) a (sub s)

theorem stack_lane (R : ℕ → ι → Space r) (a : ι) {j : ℕ} (h : j < N) (c : Fin r) :
    lane (stack (N := N) R a) j c = R j a c := by
  simp [lane,h,stack,blk,sub]

theorem inner_coords (x y : Space r) : ⟪x,y⟫ = ∑ c, x c*y c := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun c _ => by simp [mul_comm]

theorem stack_step (R : ℕ → ι → Space r) (a b : ι) (j : Fin N) :
    stack R a ⬝ᵥ (cov N r (j+1) - cov N r j) *ᵥ stack R b = ⟪R j a,R j b⟫ := by
  rw [cov_step,dotProduct]
  have he (s : Fin (N*r)) : stack R a s*((diagonal fun s : Fin (N*r) =>
      if (blk s).1 = j.1 then (1:ℝ) else 0) *ᵥ stack R b) s =
      if (blk s).1 = j.1 then stack R a s*stack R b s else 0 := by
    rw [mulVec_diagonal]
    split_ifs <;> simp
  simp_rw [he]
  rw [lane_sum (fun s => stack R a s*stack R b s),inner_coords]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [lane,j.2,stack,blk,sub]

theorem range_cut (g : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) :
    ∑ j : Fin N, (if j.1 < k then g j else 0) = ∑ j ∈ Finset.range k, g j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then g j else 0) N,←Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem stack_dot (R : ℕ → ι → Space r) (a b : ι) :
    stack (N := N) R a ⬝ᵥ stack (N := N) R b = gram R N a b := by
  have h : ∑ j : Fin N, stack (N := N) R a ⬝ᵥ (cov N r (j+1) - cov N r j) *ᵥ stack R b =
      stack (N := N) R a ⬝ᵥ stack (N := N) R b := by
    rw [←dotProduct_sum,←sum_mulVec,Fin.sum_univ_eq_sum_range
      (fun j => cov N r (j+1) - cov N r j) N,Finset.sum_range_sub,cov_schedule.one,
      cov_schedule.zero,sub_zero,one_mulVec]
  rw [←h]
  simp_rw [stack_step]
  exact Fin.sum_univ_eq_sum_range (fun j => ⟪R j a,R j b⟫) N

/-- Sum of the first projections of one label. -/
def part (R : ℕ → ι → Space r) (i : ℕ) (a : ι) (p : Input (N*r) N) : ℝ :=
  ∑ j : Fin N, p.2 j ⬝ᵥ (if j.1 < i then stack R a else 0)

theorem part_signal (R : ℕ → ι → Space r) {i i' : ℕ} (hi : i ≤ N) (hi' : i' ≤ N) (a b : ι) :
    Signal (inputs N (cov N r)) (part R i a) (part R i' b)
      (gram R i a a) (gram R i' b b) (gram R (min i i') a b) := by
  have h := input_signal (J := N) (S := cov N r) (fun j _ => cov_mono j)
    (fun j => if j.1 < i then stack R a else 0) (fun j => if j.1 < i' then stack R b else 0)
  have he {k k' : ℕ} (hk : k ≤ N) (a b : ι) :
      (∑ j : Fin N, (if j.1 < k then stack (N := N) R a else 0) ⬝ᵥ
        (cov N r (j+1) - cov N r j) *ᵥ (if j.1 < k' then stack R b else 0)) =
        gram R (min k k') a b := by
    rw [gram,←range_cut (N := N) (fun j => ⟪R j a,R j b⟫) ((min_le_left _ _).trans hk)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h₁ : j.1 < k
    · by_cases h₂ : j.1 < k'
      · rw [if_pos h₁,if_pos h₂,if_pos (lt_min h₁ h₂),stack_step]
      · rw [if_neg h₂,if_neg (fun h => h₂ (lt_min_iff.mp h).2),mulVec_zero,dotProduct_zero]
    · rw [if_neg h₁,if_neg (fun h => h₁ (lt_min_iff.mp h).1),zero_dotProduct]
  rw [he hi,he hi,he hi',min_self,min_self] at h
  exact h

end Lloyd.Joint.Stack
#print axioms Lloyd.Joint.Stack.part_signal
#print axioms Lloyd.Joint.Stack.stack_dot
