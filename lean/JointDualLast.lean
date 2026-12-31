import JointDualCompare
import Mathlib.Algebra.Order.Chebyshev
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

theorem K_strong {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    scaleK*(x-y)^2 ≤ (K x-K y)*(x-y) := by
  wlog h : y ≤ x generalizing x y
  · have := this hy hx (le_of_not_ge h)
    linarith
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
  have h₁ : x-y ≤ arcsin x-arcsin y := by
    have h₂ := lipschitzWith_sin.dist_le_mul (arcsin x) (arcsin y)
    rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,sin_arcsin hx₀ hx₁,sin_arcsin hy₀ hy₁,
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (arcsin_le_arcsin h))] at h₂
    exact h₂
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)) scaleK_pos.le
  unfold K
  nlinarith only [h₂]

theorem K_uniform {θ : ℝ} (hθ : 0 < θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |x-y| < ρ → |K x-K y| < θ := by
  have h := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (-1:ℝ) 1) K_cont.continuousOn
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuousOn_iff.mp h θ hθ
  exact ⟨ρ,hρ,fun x y hx hy hd => h x (abs_le.mp hx) y (abs_le.mp hy) hd⟩

namespace Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ} {δ β a ε θ : ℝ} {w z v : ι → ℝ}
  {A B D P R X Z : Matrix ι ι ℝ} {S : ℕ → Matrix ι ι ℝ}

local notation "𝐔" => cur w S
local notation "𝐃" => prec δ A (cur w S)
local notation "𝐑" => reach (n+1) δ P A (cur w S)

omit [DecidableEq ι] in
theorem trace_sq (hB : 0 ≤ B) (hZ : Z.IsHermitian) :
    Matrix.trace (B*Z)^2 ≤ Fintype.card ι*quadratic B Z := by
  classical
  let Q := CFC.sqrt B
  have hq : Q*Q = B := CFC.sqrt_mul_sqrt_self _ hB
  have hs : Q.IsHermitian := (nonneg_psd.mp (CFC.sqrt_nonneg B)).isHermitian
  let N := Q*Z*Q
  have hN : N.IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,hs.eq,hZ.eq]
    exact (Matrix.mul_assoc _ _ _).symm
  have h₁ : Matrix.trace (B*Z) = Matrix.trace N := by
    rw [←hq]; exact (Matrix.trace_mul_cycle Q Z Q).symm
  have h₂ : quadratic B Z = Matrix.trace (N*N) := by
    simp only [N,quadratic,←hq,Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [Matrix.mul_assoc]
  have h₃ := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => N i i)
  rw [h₁,h₂]
  refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine le_trans ?_ (single_le_sum (f := fun j => N i j*N j i) (fun j _ => ?_) (mem_univ i))
  · rw [sq]
  · rw [matSym hN j i]; exact mul_self_nonneg _

section
variable (h : Best (simplex ι a) (n+1) δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 < w i)
include h hδ hP hu

theorem Best.last_inside : Inside (𝐑 n) := by
  have hq := nonneg_psd.mp (h.reach_nn hδ hP.isHermitian (Nat.lt_succ_self n))
  have hd (i : ι) : 𝐑 n i i < 1 := by
    have h₁ := h.last_gap hδ i i
    have h₂ := (h.feas.prec_pos hδ.le w (Nat.le_succ n)).inv.diag_pos (i := i)
    rw [←h₁,hu] at h₂
    have := pos_of_mul_pos_right h₂ (by positivity)
    linarith
  intro i j
  have h₁ := (matPSD hq).entries (matSym hq.isHermitian) i j
  have hn := (matPSD hq).diagonal
  have h₂ : 𝐑 n i i*𝐑 n j j < 1 := mul_lt_one_of_nonneg_of_lt_one_left (hn i) (hd i) (hd j).le
  exact (sq_lt_one_iff_abs_lt_one _).mp (h₁.trans_lt h₂)

include hw

theorem Best.rest_sum : ∑ i, rest n w P 𝐑 𝐃 i = Matrix.trace ((𝐃 n)⁻¹*(𝐔 (n+1)-𝐔 n)) := by
  rw [Matrix.trace_mul_comm,←pair_trace _ (h.feas.prec_pos hδ.le w (Nat.le_succ n)).inv.isHermitian]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  rw [Matrix.sub_apply,h.gap_apply hδ hP hu hw]

theorem Best.rest_term (i j : ι) : w i*w j*(δ*((n+1:ℕ):ℝ)*(scaleK*(P i j-𝐑 n i j)^2)) ≤
    w i*w j*(K (P i j)-K (𝐑 n i j))*(𝐃 n)⁻¹ i j := by
  have h₁ := K_strong (corr_bound hP.posSemidef hu i j)
    (h.reach_bound hδ hP.isHermitian hu (Nat.lt_succ_self n) i j)
  rw [←h.last_gap hδ]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ δ*((n+1:ℕ):ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_pos (hw i) (hw j)).le
  push_cast at h₃ ⊢
  linarith only [h₃]

theorem Best.term_nn (i j : ι) : 0 ≤ w i*w j*(K (P i j)-K (𝐑 n i j))*(𝐃 n)⁻¹ i j :=
  le_trans (mul_nonneg (mul_pos (hw i) (hw j)).le (mul_nonneg (by positivity)
    (mul_nonneg scaleK_pos.le (sq_nonneg _)))) (h.rest_term hδ hP hu hw i j)

theorem Best.rest_nn (i : ι) : 0 ≤ rest n w P 𝐑 𝐃 i :=
  sum_nonneg fun j _ => h.term_nn hδ hP hu hw i j

theorem Best.rest_sq (hn : 1 ≤ n) (hθ : ∀ i j, |K (P i j)-K (𝐑 n i j)| ≤ θ) :
    (∑ i, rest n w P 𝐑 𝐃 i)^2 ≤ 2*Fintype.card ι/scaleK*θ^2 := by
  have hi := h.last_inside hδ hP hu
  have hs := scaleK_pos
  let Z := 𝐔 (n+1)-𝐔 n
  have hZ : 0 ≤ Z := sub_nonneg.mpr (h.feas.cur_mono w (Nat.le_succ n) le_rfl)
  have h₁ := h.test_up hδ hP hu hw (Nat.lt_succ_self n) hZ le_rfl
  rw [avg,Ico_self,sum_empty,add_zero] at h₁
  have hB := (h.feas.prec_pos hδ.le w (Nat.le_succ n)).inv
  have h₂ := quadratic_nn hB.posSemidef (nonneg_psd.mp hZ).isHermitian
  have h₃ : 1/2*quadratic (𝐃 n)⁻¹ Z ≤ dual w (𝐑 n) Z := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h₂) h₁
    rw [div_le_div_iff₀ two_pos (by positivity)]
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h₄ : dual w (𝐑 n) Z ≤ θ^2/scaleK := by
    calc _ ≤ ∑ i, ∑ j, w i*w j*(θ^2/scaleK) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          have hp := mul_pos (hw i) (hw j)
          have e₁ : Z i j = w i*w j*(K (P i j)-K (𝐑 n i j)) := h.gap_apply hδ hP hu hw i j
          have h₅ : (K (P i j)-K (𝐑 n i j))^2 ≤ θ^2 := by
            rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ i j) 2
          have h₆ := mul_le_mul_of_nonneg_left (slope_floor (hi i j)) hp.le
          rw [e₁,H,Matrix.of_apply]
          refine (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hp hs) h₆).trans ?_
          rw [mul_pow,div_le_iff₀ (mul_pos hp hs)]
          have e₂ : w i*w j*(θ^2/scaleK)*(w i*w j*scaleK) = (w i*w j)^2*θ^2 := by
            field_simp
          rw [e₂]
          exact mul_le_mul_of_nonneg_left h₅ (sq_nonneg _)
      _ = _ := by simp only [←sum_mul,←mul_sum,h.mem.2,one_mul]
  have h₅ := trace_sq (nonneg_psd.mpr hB.posSemidef) (nonneg_psd.mp hZ).isHermitian
  rw [h.rest_sum hδ hP hu hw]
  refine h₅.trans ?_
  have h₆ : quadratic (𝐃 n)⁻¹ Z ≤ 2*(θ^2/scaleK) := by linarith only [h₃,h₄]
  calc _ ≤ (Fintype.card ι:ℝ)*(2*(θ^2/scaleK)) := mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg _)
    _ = _ := by ring

theorem Best.rest_cap (hn : 1 ≤ n) (ha : 0 < a) {C T ρ : ℝ} (hC : C = 2*Fintype.card ι/scaleK)
    (hT : T = C*2^2+1) (hρ : 0 < ρ)
    (hK : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |x-y| < ρ → |K x-K y| < θ)
    (hb : T/(scaleK*a^2*ρ^2)+1 ≤ δ*((n+1:ℕ):ℝ)) : (∑ i, rest n w P 𝐑 𝐃 i)^2 ≤ C*θ^2 := by
  have hs := scaleK_pos
  have hC' : 0 ≤ C := by rw [hC]; positivity
  have hT' : 0 < T := by rw [hT]; positivity
  have hbound := h.reach_bound hδ hP.isHermitian hu (Nat.lt_succ_self n)
  have hPb := corr_bound hP.posSemidef hu
  have h₁ := h.rest_sq hδ hP hu hw hn (θ := 2) (fun i j => by
    have h₁ := K_bound (hPb i j)
    have h₂ := K_bound (hbound i j)
    exact (abs_sub _ _).trans (by linarith))
  rw [←hC] at h₁
  have hnn : 0 ≤ ∑ i, rest n w P 𝐑 𝐃 i := sum_nonneg fun i _ => h.rest_nn hδ hP hu hw i
  have h₂ : ∑ i, rest n w P 𝐑 𝐃 i < T := by
    by_contra! hc
    have h₃ := pow_le_pow_left₀ hT'.le hc 2
    have h₄ : T ≤ T^2 := by
      have : 1 ≤ T := by rw [hT]; linarith [mul_nonneg hC' (sq_nonneg (2:ℝ))]
      nlinarith
    linarith
  have h₃ (i j : ι) : |P i j-𝐑 n i j| < ρ := by
    have h₄ : w i*w j*(K (P i j)-K (𝐑 n i j))*(𝐃 n)⁻¹ i j ≤ ∑ i, rest n w P 𝐑 𝐃 i :=
      (single_le_sum (f := fun j => w i*w j*(K (P i j)-K (𝐑 n i j))*(𝐃 n)⁻¹ i j)
        (fun j _ => h.term_nn hδ hP hu hw i j) (mem_univ j)).trans
        (single_le_sum (f := fun i => rest n w P 𝐑 𝐃 i) (fun i _ => h.rest_nn hδ hP hu hw i) (mem_univ i))
    have h₅ := (h.rest_term hδ hP hu hw i j).trans h₄
    have h₆ : a^2 ≤ w i*w j := by
      rw [sq]; exact mul_le_mul (h.mem.1 i) (h.mem.1 j) ha.le (hw i).le
    have h₇ : a^2*(δ*((n+1:ℕ):ℝ)*(scaleK*(P i j-𝐑 n i j)^2)) < T :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₆ (by positivity)) (h₅.trans_lt h₂)
    by_contra! hc
    have h₈ : ρ^2 ≤ (P i j-𝐑 n i j)^2 := by
      rw [←sq_abs (P i j-_)]; exact pow_le_pow_left₀ hρ.le hc 2
    have h₉ : T < δ*((n+1:ℕ):ℝ)*(scaleK*a^2*ρ^2) := by
      rw [←div_lt_iff₀ (by positivity)]; linarith
    have h₁₀ : a^2*(δ*((n+1:ℕ):ℝ)*(scaleK*ρ^2)) ≤ a^2*(δ*((n+1:ℕ):ℝ)*(scaleK*(P i j-𝐑 n i j)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₈ hs.le)
        (by positivity)) (sq_nonneg a)
    have e : δ*((n+1:ℕ):ℝ)*(scaleK*a^2*ρ^2) = a^2*(δ*((n+1:ℕ):ℝ)*(scaleK*ρ^2)) := by ring
    linarith
  have h₄ := h.rest_sq hδ hP hu hw hn (θ := θ) fun i j => (hK _ _ (hPb i j) (hbound i j) (h₃ i j)).le
  rwa [←hC] at h₄

end

/-- For a large final rate the omitted last step is negligible. -/
theorem rest_small (hP : P.PosDef) (hu : ∀ i, P i i = 1) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (n : ℕ) (δ : ℝ), 1 ≤ n → 0 < δ → β₀ ≤ δ*((n+1:ℕ):ℝ) →
      ∀ z w A S, Best (simplex ι a) (n+1) δ P z w A S →
        ∑ i, rest n w P (reach (n+1) δ P A (cur w S)) (prec δ A (cur w S)) i ≤ η := by
  have hs := scaleK_pos
  let C : ℝ := 2*Fintype.card ι/scaleK
  have hC : 0 ≤ C := by positivity
  let θ := η/(C+1)
  have hθ : 0 < θ := by positivity
  obtain ⟨ρ,hρ,hK⟩ := K_uniform hθ
  let T := C*2^2+1
  have hT : 0 < T := by positivity
  refine ⟨T/(scaleK*a^2*ρ^2)+1,by positivity,fun n δ hn hδ hb z w A S h => ?_⟩
  have hw : ∀ i, 0 < w i := fun i => ha.trans_le (h.mem.1 i)
  have h₄ := h.rest_cap hδ hP hu hw hn ha rfl rfl hρ hK hb
  refine (abs_le_of_sq_le_sq' (h₄.trans ?_) hη.le).2
  have h₅ : C*θ^2 = η^2*(C/(C+1)^2) := by unfold θ; field_simp
  change C*θ^2 ≤ η^2
  rw [h₅]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  rw [div_le_one (by positivity)]
  nlinarith

end Trial.Quad
end Lloyd.Joint
#print axioms Lloyd.Joint.Trial.Quad.rest_small
