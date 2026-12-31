import JointStackPredict
import AccessRegion
/-! The displacement carrying the features one step late. Its second moments obey the delayed
bounds, and its correlation with the final signs is the gain. -/
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Stack
open Access (inputs Input Schedule Delayed before before_le delay_of_predictor)
variable {ι : Type} [Fintype ι] {N r : ℕ} {R S : ℕ → ι → Space r}

/-- Projection on the span of finitely many vectors, written with coefficients. -/
theorem span_coeffs (v : ι → Space r) : ∃ B : Fin r → ι → ℝ, ∀ y : Fin r → ℝ,
    (∀ i, ⟪∑ a, (∑ c, y c*B c a) • v a,v i⟫ = ∑ c, y c*v i c) ∧
      ‖∑ a, (∑ c, y c*B c a) • v a‖^2 ≤ ∑ c, y c^2 := by
  let U := Submodule.span ℝ (Set.range v)
  have he (c : Fin r) : ∃ b : ι → ℝ, ∑ a, b a • v a =
      U.starProjection (EuclideanSpace.single c (1:ℝ)) :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (U.starProjection_apply_mem _)
  choose B hB using he
  refine ⟨B,fun y => ?_⟩
  have hs : ∑ a, (∑ c, y c*B c a) • v a = U.starProjection (WithLp.toLp 2 y) := by
    have hy : (WithLp.toLp 2 y : Space r) = ∑ c, y c • EuclideanSpace.single c (1:ℝ) := by
      ext i
      simp [Pi.single_apply]
    rw [hy,map_sum]
    simp_rw [map_smul,←hB,Finset.sum_smul,Finset.smul_sum,smul_smul]
    exact Finset.sum_comm
  rw [hs]
  constructor
  · intro i
    have hi : U.starProjection (v i) = v i :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_range_self i))
    rw [Submodule.inner_starProjection_left_eq_right,hi,inner_coords]
  · have h₁ := U.norm_starProjection_apply_le (WithLp.toLp 2 y)
    have h₂ : ‖(WithLp.toLp 2 y : Space r)‖^2 = ∑ c, y c^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    rw [←h₂]
    exact pow_le_pow_left₀ (norm_nonneg _) h₁ 2

/-- Features moved to the coordinates of the next step. -/
def shift (R : ℕ → ι → Space r) (B : ℕ → Fin r → ι → ℝ) (p : Input (N*r) N) (s : Fin (N*r)) : ℝ :=
  ∑ n ∈ Finset.range N, if (blk s).1 = n+1 then ∑ a, B n (sub s) a*inc R n a p else 0

theorem shift_dot (R : ℕ → ι → Space r) (B : ℕ → Fin r → ι → ℝ) (p : Input (N*r) N)
    (y : Fin (N*r) → ℝ) : y ⬝ᵥ shift R B p =
      ∑ n ∈ Finset.range N, ∑ a, (∑ c, lane y (n+1) c*B n c a)*inc R n a p := by
  rw [dotProduct]
  simp_rw [shift,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he (s : Fin (N*r)) : y s*(if (blk s).1 = n+1 then ∑ a, B n (sub s) a*inc R n a p else 0) =
      if (blk s).1 = n+1 then y s*(fun c => ∑ a, B n c a*inc R n a p) (sub s) else 0 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [lane_sum (fun s => y s*(fun c => ∑ a, B n c a*inc R n a p) (sub s)),
    Finset.sum_congr rfl fun c _ => lane_mul y (fun c => ∑ a, B n c a*inc R n a p) (n+1) c]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => (mul_assoc _ _ _).symm

theorem shift_meas (R : ℕ → ι → Space r) (B : ℕ → Fin r → ι → ℝ) :
    Measurable (shift (N := N) R B) := by
  refine measurable_pi_iff.2 fun s => Finset.measurable_sum _ fun n _ => ?_
  split_ifs
  · exact Finset.measurable_sum _ fun a _ => (inc_meas R n a).const_mul _
  · exact measurable_const

theorem shift_memLp (R : ℕ → ι → Space r) (B : ℕ → Fin r → ι → ℝ) :
    MemLp (shift (N := N) R B) 2 (inputs N (cov N r)) := by
  refine memLp_pi_iff.2 fun s => ?_
  refine memLp_finsetSum (Finset.range N) fun n _ => ?_
  split_ifs
  · refine memLp_finsetSum Finset.univ fun a _ => ?_
    refine MemLp.const_mul ?_ _
    exact MemLp.of_bound (inc_meas R n a).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).le.trans (inc_bound R n a p))
  · exact MemLp.zero

omit [Fintype ι] in
theorem inc_integrable (R : ℕ → ι → Space r) (n j : ℕ) (a b : ι) :
    Integrable (fun p => inc R n a p*inc R j b p) (inputs N (cov N r)) := by
  have he (p : Input (N*r) N) : inc R n a p*inc R j b p =
      (pre R (n+1) a p*pre R (j+1) b p - pre R (n+1) a p*pre R j b p) -
      (pre R n a p*pre R (j+1) b p - pre R n a p*pre R j b p) := by
    simp only [inc];ring
  simp_rw [he]
  exact ((pre_integrable R _ _ a b).sub (pre_integrable R _ _ a b)).sub
    ((pre_integrable R _ _ a b).sub (pre_integrable R _ _ a b))

omit [Fintype ι] in
theorem inc_phase_integrable (R : ℕ → ι → Space r) (n : ℕ) (a b : ι) :
    Integrable (fun p : Input (N*r) N => inc R n a p*phase (∑ j, p.2 j ⬝ᵥ stack R b))
      (inputs N (cov N r)) := by
  have hm : Measurable (fun p : Input (N*r) N => phase (∑ j, p.2 j ⬝ᵥ stack R b)) :=
    phase_measurable.comp (by unfold dotProduct;fun_prop)
  apply (integrable_const (2:ℝ)).mono' ((inc_meas R n a).mul hm).aestronglyMeasurable
  filter_upwards with p
  change ‖inc R n a p*phase _‖ ≤ 2
  rw [Real.norm_eq_abs,abs_mul,abs_phase,mul_one]
  exact inc_bound R n a p

variable (h : Blocks R S N)
include h

theorem shift_energy {B : ℕ → Fin r → ι → ℝ}
    (hB : ∀ n, ∀ y : Fin r → ℝ, ‖∑ a, (∑ c, y c*B n c a) • S n a‖^2 ≤ ∑ c, y c^2)
    (y : Fin (N*r) → ℝ) : ∫ p, (y ⬝ᵥ shift R B p)^2 ∂(inputs N (cov N r)) ≤
      ∑ n ∈ Finset.range N, ∑ c, lane y (n+1) c^2 := by
  set w : ℕ → ι → ℝ := fun n a => ∑ c, lane y (n+1) c*B n c a with hw
  have he (p : Input (N*r) N) : (y ⬝ᵥ shift R B p)^2 = ∑ n ∈ Finset.range N,
      ∑ j ∈ Finset.range N, ∑ a, ∑ b, (w n a*w j b)*(inc R n a p*inc R j b p) := by
    rw [shift_dot,sq,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [he]
  have hi (n j : ℕ) (a b : ι) : Integrable (fun p => (w n a*w j b)*(inc R n a p*inc R j b p))
      (inputs N (cov N r)) := (inc_integrable R n j a b).const_mul _
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi n j a b]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' := Finset.mem_range.1 hn
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => hi n j a b]
  refine le_trans (le_of_eq ?_) (hB n (lane y (n+1)))
  have hj (j : ℕ) (hj : j ∈ Finset.range N) :
      ∫ p, ∑ a, ∑ b, (w n a*w j b)*(inc R n a p*inc R j b p) ∂(inputs N (cov N r)) =
        ∑ a, ∑ b, (w n a*w j b)*(if n = j then ⟪S n a,S n b⟫ else 0) := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi n j a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hi n j a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul,inc_gram h hn' (Finset.mem_range.1 hj)]
  rw [Finset.sum_congr rfl hj,Finset.sum_eq_single n]
  · simp only [if_true]
    rw [←real_inner_self_eq_norm_sq,sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]
  · intro j _ hne
    simp [hne.symm]
  · exact fun e => absurd hn e

theorem shift_gain {B : ℕ → Fin r → ι → ℝ}
    (hB : ∀ n, ∀ y : Fin r → ℝ, ∀ i, ⟪∑ a, (∑ c, y c*B n c a) • S n a,S n i⟫ = ∑ c, y c*S n i c)
    (i : ι) : ∫ p, (stack R i ⬝ᵥ shift R B p)*phase (∑ j, p.2 j ⬝ᵥ stack R i)
      ∂(inputs N (cov N r)) = gain R S N i := by
  set y : Fin (N*r) → ℝ := stack R i with hy
  set w : ℕ → ι → ℝ := fun n a => ∑ c, lane y (n+1) c*B n c a with hw
  have he (p : Input (N*r) N) : (y ⬝ᵥ shift R B p)*phase (∑ j, p.2 j ⬝ᵥ y) =
      ∑ n ∈ Finset.range N, ∑ a, w n a*(inc R n a p*phase (∑ j, p.2 j ⬝ᵥ stack R i)) := by
    rw [shift_dot,Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
  simp_rw [he]
  have hi (n : ℕ) (a : ι) := (inc_phase_integrable (N := N) R n a i).const_mul (w n a)
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun a _ => hi n a,gain]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.1 hn
  rw [integral_finsetSum _ fun a _ => hi n a]
  simp_rw [integral_const_mul,inc_last h hn']
  have hs : ∑ a, w n a*⟪S n a,S n i⟫ = ⟪∑ a, w n a • S n a,S n i⟫ := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun a _ => (real_inner_smul_left _ _ _).symm
  rw [hs,hB n (lane y (n+1)) i,inner_coords]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hl : n+1 < N
  · rw [hy,stack_lane R i hl]
  · rw [h.pad (n+1) (by omega)]
    simp [lane,hl]

/-- The bounds needed from a displacement. -/
theorem shift_delayed {B : ℕ → Fin r → ι → ℝ}
    (hB : ∀ n, ∀ y : Fin r → ℝ, ‖∑ a, (∑ c, y c*B n c a) • S n a‖^2 ≤ ∑ c, y c^2) :
    Delayed N (cov N r) (1-cov N r 1) (shift R B) := by
  -- energy of a vector supported on the late steps
  have hE (j : ℕ) (y : Fin (N*r) → ℝ) : ∑ n ∈ Finset.range N, ∑ c,
      lane (fun s => if j < (blk s).1 then y s else 0) (n+1) c^2 ≤
        y ⬝ᵥ (1-cov N r (j+1)) *ᵥ y := by
    set z : Fin (N*r) → ℝ := fun s => if j < (blk s).1 then y s else 0 with hz
    have hc (n : ℕ) : ∑ c, lane z n c^2 = ∑ s, if (blk s).1 = n then z s^2 else 0 := by
      rw [lane_sum (fun s => z s^2)]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold lane
      split_ifs <;> simp
    simp_rw [hc]
    rw [Finset.sum_comm,dotProduct]
    refine Finset.sum_le_sum fun s _ => ?_
    have hs : (1-cov N r (j+1)) = diagonal fun s : Fin (N*r) =>
        if j < (blk s).1 then (1:ℝ) else 0 := by
      rw [cov,←diagonal_one,diagonal_sub]
      congr 1
      funext s
      by_cases hs : j < (blk s).1
      · rw [if_pos hs,if_neg (by omega),sub_zero]
      · rw [if_neg hs,if_pos (by omega),sub_self]
    rw [hs,mulVec_diagonal]
    have hp : ∑ n ∈ Finset.range N, (if (blk s).1 = n+1 then z s^2 else 0) ≤ z s^2 := by
      by_cases h₀ : (blk s).1 = 0
      · rw [Finset.sum_eq_zero fun n _ => by rw [if_neg (by omega)]]
        exact sq_nonneg _
      · rw [Finset.sum_eq_single ((blk s).1-1)]
        · split_ifs
          · exact le_rfl
          · exact sq_nonneg _
        · intro n _ hn
          rw [if_neg (by omega)]
        · intro hn
          exact absurd (Finset.mem_range.2 (by have := (blk s).2;omega)) hn
    refine hp.trans (le_of_eq ?_)
    simp only [hz]
    split_ifs <;> ring
  refine ⟨shift_meas R B,shift_memLp R B,fun a => ?_,fun j hj a => ?_⟩
  · have he (p : Input (N*r) N) : a ⬝ᵥ shift R B p =
        (fun s => if 0 < (blk s).1 then a s else 0) ⬝ᵥ shift R B p := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h₀ : 0 < (blk s).1
      · simp only [if_pos h₀]
      · have : shift R B p s = 0 := Finset.sum_eq_zero fun n _ => by rw [if_neg (by omega)]
        rw [this,mul_zero,mul_zero]
    simp_rw [he]
    exact (shift_energy h hB _).trans (hE 0 a)
  · let G : Input (N*r) N → Fin (N*r) → ℝ := fun p s => if (blk s).1 ≤ j then shift R B p s else 0
    have hG : MemLp G 2 (inputs N (cov N r)) := by
      refine memLp_pi_iff.2 fun s => ?_
      have hs := memLp_pi_iff.1 (shift_memLp (N := N) R B) s
      by_cases h₀ : (blk s).1 ≤ j
      · simp only [G,if_pos h₀];exact hs
      · simp only [G,if_neg h₀];exact MemLp.zero
    have hk : Measurable[before (N*r) N j] G := by
      refine @measurable_pi_lambda _ _ _ (before (N*r) N j) _ _ fun s => ?_
      by_cases h₀ : (blk s).1 ≤ j
      · simp only [G,if_pos h₀,shift]
        refine Finset.measurable_sum _ fun n _ => ?_
        split_ifs with h₁
        · exact Finset.measurable_sum _ fun a _ => (inc_known (by omega) a).const_mul _
        · exact measurable_const
      · simp only [G,if_neg h₀]
        exact measurable_const
    refine delay_of_predictor (before_le _ _ _) (shift_memLp R B) hG hk.stronglyMeasurable a ?_
    have he (p : Input (N*r) N) : a ⬝ᵥ (shift R B p - G p) =
        (fun s => if j < (blk s).1 then a s else 0) ⬝ᵥ shift R B p := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h₀ : (blk s).1 ≤ j
      · simp [G,h₀,not_lt.mpr h₀]
      · simp [G,h₀,not_le.mp h₀]
    simp_rw [he]
    exact (shift_energy h hB _).trans (hE j a)

omit h in
/-- **From finite joint data to a delayed displacement.** The labels are read by unit vectors
with the final Gram matrix, and the correlation with the final signs is the gain. -/
theorem displacement (h : Blocks R S N) : ∃ D : Input (N*r) N → Fin (N*r) → ℝ,
    Delayed N (cov N r) (1-cov N r 1) D ∧
    ∀ i, ∫ p, (stack R i ⬝ᵥ D p)*phase (∑ j, p.2 j ⬝ᵥ stack R i) ∂(inputs N (cov N r)) =
      gain R S N i := by
  choose B hB using fun n => span_coeffs (S n)
  exact ⟨shift R B,shift_delayed h fun n y => (hB n y).2,shift_gain h fun n y => (hB n y).1⟩

end Lloyd.Joint.Stack
#print axioms Lloyd.Joint.Stack.displacement
