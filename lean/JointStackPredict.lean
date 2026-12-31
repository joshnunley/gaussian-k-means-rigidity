import JointStackCells
import JointKernelOrder
/-! Predictions of the final signs after each step. Their increments have the prescribed
feature Grams, and pair with the final sign in the same way. -/
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Stack
open Access (inputs Input Schedule before)
variable {ι : Type} [Fintype ι] {N r : ℕ} {R S : ℕ → ι → Space r}

/-- Prediction of the final sign of a label after `i` steps. -/
def pre (R : ℕ → ι → Space r) (i : ℕ) (a : ι) (p : Input (N*r) N) : ℝ :=
  forecast (1-gram R i a a) (part R i a p)

/-- Change of the prediction in one step. -/
def inc (R : ℕ → ι → Space r) (n : ℕ) (a : ι) (p : Input (N*r) N) : ℝ :=
  pre R (n+1) a p - pre R n a p

omit [Fintype ι] in
theorem part_meas (R : ℕ → ι → Space r) (i : ℕ) (a : ι) :
    Measurable (part (N := N) R i a) := by
  unfold part dotProduct;fun_prop

omit [Fintype ι] in
theorem pre_meas (R : ℕ → ι → Space r) (i : ℕ) (a : ι) :
    Measurable (pre (N := N) R i a) := (forecast_measurable _).comp (part_meas R i a)

omit [Fintype ι] in
theorem inc_meas (R : ℕ → ι → Space r) (i : ℕ) (a : ι) :
    Measurable (inc (N := N) R i a) := (pre_meas R _ a).sub (pre_meas R _ a)

omit [Fintype ι] in
theorem pre_bound (R : ℕ → ι → Space r) (i : ℕ) (a : ι) (p : Input (N*r) N) :
    |pre R i a p| ≤ 1 := forecast_bound _ _

omit [Fintype ι] in
theorem inc_bound (R : ℕ → ι → Space r) (i : ℕ) (a : ι) (p : Input (N*r) N) :
    |inc R i a p| ≤ 2 := by
  have h := abs_sub (pre R (i+1) a p) (pre R i a p)
  have h₁ := pre_bound R (i+1) a p
  have h₂ := pre_bound R i a p
  unfold inc
  linarith

omit [Fintype ι] in
theorem pre_integrable (R : ℕ → ι → Space r) (i j : ℕ) (a b : ι) :
    Integrable (fun p => pre R i a p*pre R j b p) (inputs N (cov N r)) :=
  forecast_prod_integrable (part_meas R i a) (part_meas R j b) _ _

variable (h : Blocks R S N)
include h

theorem gram_abs {i : ℕ} (a b : ι) : |gram R i a b| ≤ 1 := h.path.bound i a b

theorem pre_gram {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (a b : ι) :
    ∫ p, pre R i a p*pre R j b p ∂(inputs N (cov N r)) = K (gram R (min i j) a b) :=
  (part_signal R hi hj a b).forecast_gram (h.mass_le a i) (h.mass_le b j) (gram_abs h a b)

theorem inc_pre {n j : ℕ} (hn : n < N) (hj : j ≤ N) (a b : ι) :
    ∫ p, inc R n a p*pre R j b p ∂(inputs N (cov N r)) =
      if n < j then ⟪S n a,S n b⟫ else 0 := by
  simp_rw [inc,sub_mul]
  rw [integral_sub (pre_integrable R _ _ a b) (pre_integrable R _ _ a b),pre_gram h hn hj,
    pre_gram h hn.le hj]
  split_ifs with hl
  · rw [min_eq_left hl,min_eq_left hl.le,h.kernel n hn]
  · rw [min_eq_right (by omega),min_eq_right (by omega),sub_self]

theorem inc_gram {n j : ℕ} (hn : n < N) (hj : j < N) (a b : ι) :
    ∫ p, inc R n a p*inc R j b p ∂(inputs N (cov N r)) =
      if n = j then ⟪S n a,S n b⟫ else 0 := by
  have hi (k : ℕ) : Integrable (fun p => inc R n a p*pre R k b p) (inputs N (cov N r)) := by
    simp_rw [inc,sub_mul]
    exact (pre_integrable R _ _ a b).sub (pre_integrable R _ _ a b)
  have he (p : Input (N*r) N) : inc R n a p*inc R j b p =
      inc R n a p*pre R (j+1) b p - inc R n a p*pre R j b p := by
    rw [←mul_sub];rfl
  simp_rw [he]
  rw [integral_sub (hi _) (hi _),inc_pre h hn hj,inc_pre h hn hj.le]
  rcases lt_trichotomy n j with hl|hl|hl
  · rw [if_pos (by omega),if_pos hl,if_neg hl.ne,sub_self]
  · rw [if_pos (by omega),if_neg (by omega),if_pos hl,sub_zero]
  · rw [if_neg (by omega),if_neg (by omega),if_neg hl.ne',sub_self]

omit [Fintype ι] in
theorem pre_last (a : ι) (p : Input (N*r) N) :
    pre R N a p = phase (∑ j, p.2 j ⬝ᵥ stack R a) := by
  have hu : gram R N a a = 1 := h.unit a
  rw [pre,hu,sub_self,forecast_zero,part]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [if_pos j.2]

theorem inc_last {n : ℕ} (hn : n < N) (a b : ι) :
    ∫ p, inc R n a p*phase (∑ j, p.2 j ⬝ᵥ stack R b) ∂(inputs N (cov N r)) =
      ⟪S n a,S n b⟫ := by
  have he := inc_pre h hn le_rfl a b
  simp_rw [pre_last h] at he
  rw [he,if_pos hn]

omit [Fintype ι] h in
/-- What is known after `j` increments. -/
theorem part_known {i j : ℕ} (hi : i ≤ j) (a : ι) :
    Measurable[before (N*r) N j] (part (N := N) R i a) := by
  have hb : Measurable[before (N*r) N j] (fun p : Input (N*r) N =>
      (p.1,fun i : {i : Fin N // i.1 < j} => p.2 i)) := comap_measurable _
  refine Finset.measurable_sum _ fun k _ => ?_
  split_ifs with hk
  · have hc : Measurable (fun q : unitInterval × ({i : Fin N // i.1 < j} → Fin (N*r) → ℝ) =>
        q.2 ⟨k,hk.trans_le hi⟩ ⬝ᵥ stack R a) := by
      unfold dotProduct;fun_prop
    exact hc.comp hb
  · simp only [dotProduct_zero]
    exact measurable_const

omit [Fintype ι] h in
theorem inc_known {n j : ℕ} (hn : n < j) (a : ι) :
    Measurable[before (N*r) N j] (inc (N := N) R n a) :=
  ((forecast_measurable _).comp (part_known hn a)).sub
    ((forecast_measurable _).comp (part_known hn.le a))

end Lloyd.Joint.Stack
#print axioms Lloyd.Joint.Stack.inc_gram
#print axioms Lloyd.Joint.Stack.inc_last
#print axioms Lloyd.Joint.Stack.inc_known
