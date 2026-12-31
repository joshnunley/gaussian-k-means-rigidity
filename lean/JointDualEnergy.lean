import JointDualWeight
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ} {δ β a ε : ℝ} {w z v : ι → ℝ}
  {A D P R X Z : Matrix ι ι ℝ} {S : ℕ → Matrix ι ι ℝ}

local notation "𝐔" => cur w S
local notation "𝐃" => prec δ A (cur w S)
local notation "𝐑" => reach (n+1) δ P A (cur w S)

/-- Weighted gains of the walk, one term for every step. -/
def flow (n : ℕ) (R D : ℕ → Matrix ι ι ℝ) (i : ι) : ℝ :=
  (R 0*D 0) i i+∑ k ∈ range n, ((R (k+1)-R k)*D (k+1)) i i

/-- Contribution of the last step, which is not used by the walk. -/
def rest (n : ℕ) (w : ι → ℝ) (P : Matrix ι ι ℝ) (R D : ℕ → Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ b, w i*w b*(K (P i b)-K (R n i b))*(D n)⁻¹ i b

section
variable (h : Best (simplex ι a) (n+1) δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 < w i)
include h hδ

theorem Best.last_gap (i j : ι) : δ*((n:ℝ)+1)*(P i j-𝐑 n i j) = (𝐃 n)⁻¹ i j := by
  have h₁ := congrFun (congrFun (h.feas.reach_last (δ := δ) (Nat.succ_pos n) w) i) j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Nat.succ_sub_one,Nat.cast_succ] at h₁
  rw [h₁,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem Best.step_gap (hk : k < n) (i j : ι) :
    δ*((k:ℝ)+1)*(𝐑 (k+1) i j-𝐑 k i j) = (𝐃 k)⁻¹ i j-(𝐃 (k+1))⁻¹ i j := by
  have h₁ := congrFun (congrFun (h.feas.reach_step (δ := δ) w (show k+1 < n+1 by omega)) i) j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h₁
  rw [h₁,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

omit hδ in
theorem Best.cur_sym (hk : k ≤ n+1) (i j : ι) : 𝐔 k i j = 𝐔 k j i :=
  matSym (nonneg_psd.mp (h.feas.cur_nn w hk)).isHermitian i j

theorem Best.inv_sym (hk : k ≤ n+1) (i j : ι) : (𝐃 k)⁻¹ i j = (𝐃 k)⁻¹ j i :=
  matSym (h.feas.prec_pos hδ.le w hk).inv.isHermitian i j

theorem Best.incr_mul (hk : k < n) :
    (𝐔 (k+1)-𝐔 k)*(𝐃 k)⁻¹ = 𝐃 (k+1)*(𝐑 (k+1)-𝐑 k) := by
  have hD := h.feas.prec_pos hδ.le w (show k ≤ n+1 by omega)
  have hD' := h.feas.prec_pos hδ.le w (show k+1 ≤ n+1 by omega)
  have hne : δ*((k:ℝ)+1) ≠ 0 := by positivity
  have h₁ : 𝐔 (k+1)-𝐔 k = (δ*((k:ℝ)+1))⁻¹ • (𝐃 (k+1)-𝐃 k) := by
    rw [prec_succ,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hne,one_smul]
  rw [h₁,h.feas.reach_step w (by omega),Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.sub_mul,
    mul_nonsing_inv _ (PosDef.unit hD),mul_nonsing_inv _ (PosDef.unit hD')]

theorem Best.first_mul (hP : P.PosDef) : 𝐔 0*(𝐃 0)⁻¹ = 𝐃 0*𝐑 0 := by
  rw [prec_zero,h.initial hδ (Nat.succ_pos n) hP.isHermitian,Matrix.mul_assoc A⁻¹,←Matrix.mul_assoc A,
    mul_nonsing_inv _ (PosDef.unit h.feas.pos),one_mul]

omit hδ in
omit h in
omit [DecidableEq ι] in
theorem diag_swap {M N : Matrix ι ι ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) (i : ι) :
    (M*N) i i = (N*M) i i := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [matSym hM i j,matSym hN j i,mul_comm]

theorem Best.flow_eq (hP : P.PosDef) (i : ι) : flow n 𝐑 𝐃 i =
    ∑ b, 𝐔 0 i b*(𝐃 0)⁻¹ i b+∑ k ∈ range n, ∑ b, (𝐔 (k+1) i b-𝐔 k i b)*(𝐃 k)⁻¹ i b := by
  have hr (k : ℕ) (hk : k ≤ n) := h.feas.reach_herm hδ hP.isHermitian w (show k < n+1 by omega)
  have hD (k : ℕ) (hk : k ≤ n) := (h.feas.prec_pos hδ.le w (show k ≤ n+1 by omega)).isHermitian
  have e₀ : (𝐑 0*𝐃 0) i i = ∑ b, 𝐔 0 i b*(𝐃 0)⁻¹ i b := by
    rw [diag_swap (hr 0 (Nat.zero_le n)) (hD 0 (Nat.zero_le n)),←h.first_mul hδ hP,Matrix.mul_apply]
    exact sum_congr rfl fun b _ => by rw [h.inv_sym hδ (Nat.zero_le _) b i]
  rw [flow,e₀]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [diag_swap ((hr (k+1) hk).sub (hr k hk.le)) (hD (k+1) hk),←h.incr_mul hδ hk,Matrix.mul_apply]
  exact sum_congr rfl fun b _ => by rw [h.inv_sym hδ (by omega) b i,Matrix.sub_apply]

include hP hu hw

theorem Best.cur_apply (hk : k ≤ n) (i j : ι) : 𝐔 k i j = w i*w j*K (𝐑 k i j) := by
  rw [←h.cur_eq hδ hP hu hw (show k < n+1 by omega)]; rfl

omit hδ hP hu hw in
theorem Best.cur_last (i j : ι) : 𝐔 (n+1) i j = w i*w j*K (P i j) := by
  rw [cur,h.feas.last]; rfl

theorem Best.gap_apply (i j : ι) : 𝐔 (n+1) i j-𝐔 n i j = w i*w j*(K (P i j)-K (𝐑 n i j)) := by
  rw [h.cur_last,h.cur_apply hδ hP hu hw le_rfl]; ring

omit h hδ hu hw hP [DecidableEq ι] in
theorem corr_bound (hP : P.PosSemidef) (hu : ∀ i, P i i = 1) (i j : ι) : |P i j| ≤ 1 :=
  (matPSD hP).entry_le (matSym hP.isHermitian) (fun i => (hu i).le) i j

/-- Upper estimate of the weight derivative in every coordinate. -/
theorem Best.rate_le (i : ι) : w i*rate n δ P w 𝐑 i ≤ flow n 𝐑 𝐃 i+rest n w P 𝐑 𝐃 i := by
  have hPb := corr_bound hP.posSemidef hu
  have hRb (k : ℕ) (hk : k ≤ n) := h.reach_bound hδ hP.isHermitian hu (show k < n+1 by omega)
  have e₁ : w i*rate n δ P w 𝐑 i = ∑ b, w i*w b*(δ*∑ j ∈ range (n+1), (chi (P i b)-chi (𝐑 j i b))) := by
    rw [rate,sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring
  have hb (b : ι) : w i*w b*(δ*∑ j ∈ range (n+1), (chi (P i b)-chi (𝐑 j i b))) ≤
      ∑ k ∈ range n, 𝐔 (k+1) i b*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b)+𝐔 (n+1) i b*(𝐃 n)⁻¹ i b := by
    rw [abel_last]
    have hp := (mul_pos (hw i) (hw b)).le
    have h₁ (k : ℕ) (hk : k ∈ range n) : w i*w b*(δ*(((k:ℝ)+1)*(chi (𝐑 (k+1) i b)-chi (𝐑 k i b)))) ≤
        𝐔 (k+1) i b*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b) := by
      have hk := mem_range.mp hk
      have h₂ := chi_support (hRb (k+1) hk i b) (hRb k hk.le i b)
      rw [h.cur_apply hδ hP hu hw hk,←h.step_gap hδ hk]
      calc _ ≤ w i*w b*(δ*(((k:ℝ)+1)*(K (𝐑 (k+1) i b)*(𝐑 (k+1) i b-𝐑 k i b)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (by linarith only [h₂]) (by positivity)) hδ.le) hp
        _ = _ := by ring
    have h₃ : w i*w b*(δ*(((n:ℝ)+1)*(chi (P i b)-chi (𝐑 n i b)))) ≤ 𝐔 (n+1) i b*(𝐃 n)⁻¹ i b := by
      have h₂ := chi_support (hPb i b) (hRb n le_rfl i b)
      rw [h.cur_last,←h.last_gap hδ]
      calc _ ≤ w i*w b*(δ*(((n:ℝ)+1)*(K (P i b)*(P i b-𝐑 n i b)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (by linarith only [h₂]) (by positivity)) hδ.le) hp
        _ = _ := by ring
    have h₄ := sum_le_sum h₁
    rw [mul_add δ,mul_add,mul_sum,mul_sum]
    exact add_le_add h₄ h₃
  rw [e₁]
  refine (sum_le_sum fun b _ => hb b).trans_eq ?_
  rw [h.flow_eq hδ hP,sum_congr rfl fun b _ => abel_swap (fun k => 𝐔 k i b) (fun k => (𝐃 k)⁻¹ i b) n,
    sum_add_distrib,sum_add_distrib,sum_comm (s := univ)]
  congr 1
  exact sum_congr rfl fun b _ => by rw [h.gap_apply hδ hP hu hw]

/-- Lower estimate of the total weight derivative. -/
theorem Best.rate_total (hδn : δ*((n+1:ℕ):ℝ) = β) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hs : ∀ k < n, Matrix.trace (𝐑 (k+1)-𝐑 k) ≤ ε) :
    ∑ i, flow n 𝐑 𝐃 i-β*ε ≤ ∑ i, w i*rate n δ P w 𝐑 i := by
  have hPb := corr_bound hP.posSemidef hu
  have hRb (k : ℕ) (hk : k ≤ n) := h.reach_bound hδ hP.isHermitian hu (show k < n+1 by omega)
  have e₁ (i : ι) : w i*rate n δ P w 𝐑 i = ∑ b, w i*w b*(δ*∑ j ∈ range (n+1), (chi (P i b)-chi (𝐑 j i b))) := by
    rw [rate,sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring
  have hb (i b : ι) : ∑ k ∈ range n, 𝐔 k i b*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b)+𝐔 n i b*(𝐃 n)⁻¹ i b ≤
      w i*w b*(δ*∑ j ∈ range (n+1), (chi (P i b)-chi (𝐑 j i b))) := by
    rw [abel_last]
    have hp := (mul_pos (hw i) (hw b)).le
    have h₁ (k : ℕ) (hk : k ∈ range n) : 𝐔 k i b*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b) ≤
        w i*w b*(δ*(((k:ℝ)+1)*(chi (𝐑 (k+1) i b)-chi (𝐑 k i b)))) := by
      have hk := mem_range.mp hk
      have h₂ := chi_support (hRb k hk.le i b) (hRb (k+1) hk i b)
      rw [h.cur_apply hδ hP hu hw hk.le,←h.step_gap hδ hk]
      calc _ = w i*w b*(δ*(((k:ℝ)+1)*(K (𝐑 k i b)*(𝐑 (k+1) i b-𝐑 k i b)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (by linarith only [h₂]) (by positivity)) hδ.le) hp
    have h₃ : 𝐔 n i b*(𝐃 n)⁻¹ i b ≤ w i*w b*(δ*(((n:ℝ)+1)*(chi (P i b)-chi (𝐑 n i b)))) := by
      have h₂ := chi_support (hRb n le_rfl i b) (hPb i b)
      rw [h.cur_apply hδ hP hu hw le_rfl,←h.last_gap hδ]
      calc _ = w i*w b*(δ*(((n:ℝ)+1)*(K (𝐑 n i b)*(P i b-𝐑 n i b)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (by linarith only [h₂]) (by positivity)) hδ.le) hp
    have h₄ := sum_le_sum h₁
    rw [mul_add δ,mul_add,mul_sum,mul_sum]
    exact add_le_add h₄ h₃
  have hloss (k : ℕ) (hk : k ∈ range n) :
      ∑ i, ∑ b, (𝐔 (k+1) i b-𝐔 k i b)*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b) ≤
        β*ε*(Matrix.trace (𝐔 (k+1))-Matrix.trace (𝐔 k)) := by
    have hk := mem_range.mp hk
    have hx := sub_nonneg.mpr (h.feas.reach_mono hδ w (show k+1 < n+1 by omega))
    have hU := sub_nonneg.mpr (h.feas.cur_mono w (show k ≤ k+1 by omega) (show k+1 ≤ n+1 by omega))
    have h₁ := trace_mul_le hU (trace_cap hx)
    rw [Matrix.trace_mul_comm,←pair_trace _ (nonneg_psd.mp hx).isHermitian,
      Matrix.trace_sub (𝐔 (k+1))] at h₁
    have h₂ : Matrix.trace (𝐑 (k+1)-𝐑 k)*(Matrix.trace (𝐔 (k+1))-Matrix.trace (𝐔 k)) ≤
        ε*(Matrix.trace (𝐔 (k+1))-Matrix.trace (𝐔 k)) :=
      mul_le_mul_of_nonneg_right (hs k hk) (by rw [←Matrix.trace_sub]; exact trace_nn hU)
    have h₃ : δ*((k:ℝ)+1) ≤ β := by
      rw [←hδn]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show k+1 ≤ n+1 by omega)) hδ.le
    have h₄ : 0 ≤ ε*(Matrix.trace (𝐔 (k+1))-Matrix.trace (𝐔 k)) :=
      mul_nonneg hε (by rw [←Matrix.trace_sub]; exact trace_nn hU)
    calc _ = δ*((k:ℝ)+1)*Trial.pairing (𝐔 (k+1)-𝐔 k) (𝐑 (k+1)-𝐑 k) := by
          simp only [Trial.pairing,mul_sum]
          refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
          rw [←h.step_gap hδ hk,Matrix.sub_apply,Matrix.sub_apply]; ring
      _ ≤ δ*((k:ℝ)+1)*(ε*(Matrix.trace (𝐔 (k+1))-Matrix.trace (𝐔 k))) :=
          mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)
      _ ≤ β*(ε*(Matrix.trace (𝐔 (k+1))-Matrix.trace (𝐔 k))) := mul_le_mul_of_nonneg_right h₃ h₄
      _ = _ := by ring
  have hloss' : ∑ k ∈ range n, ∑ i, ∑ b, (𝐔 (k+1) i b-𝐔 k i b)*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b) ≤ β*ε := by
    refine (sum_le_sum hloss).trans ?_
    rw [←mul_sum,sum_range_sub (fun k => Matrix.trace (𝐔 k))]
    have h₁ := h.feas.cur_trace hu ha h.mem (show n ≤ n+1 by omega)
    have h₂ := trace_nn (h.feas.cur_nn w (Nat.zero_le (n+1)))
    have h₃ : 0 ≤ β*ε := mul_nonneg (by rw [←hδn]; positivity) hε
    exact mul_le_of_le_one_right h₃ (by linarith only [h₁,h₂])
  have h₅ : ∑ i, flow n 𝐑 𝐃 i-∑ k ∈ range n, ∑ i, ∑ b,
      (𝐔 (k+1) i b-𝐔 k i b)*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b) =
        ∑ i, ∑ b, (∑ k ∈ range n, 𝐔 k i b*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b)+𝐔 n i b*(𝐃 n)⁻¹ i b) := by
    have h₆ (i b : ι) : ∑ k ∈ range n, 𝐔 k i b*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b)+𝐔 n i b*(𝐃 n)⁻¹ i b =
        𝐔 0 i b*(𝐃 0)⁻¹ i b+∑ k ∈ range n, (𝐔 (k+1) i b-𝐔 k i b)*(𝐃 k)⁻¹ i b-
          ∑ k ∈ range n, (𝐔 (k+1) i b-𝐔 k i b)*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b) := by
      have := abel_swap (fun k => 𝐔 k i b) (fun k => (𝐃 k)⁻¹ i b) n
      have h₇ : ∑ k ∈ range n, (𝐔 (k+1) i b-𝐔 k i b)*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b) =
          ∑ k ∈ range n, 𝐔 (k+1) i b*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b)-
            ∑ k ∈ range n, 𝐔 k i b*((𝐃 k)⁻¹ i b-(𝐃 (k+1))⁻¹ i b) := by
        rw [←sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
      rw [h₇]
      linarith only [this]
    simp only [h₆,sum_sub_distrib,sum_add_distrib,h.flow_eq hδ hP]
    rw [sum_comm (s := range n) (t := univ)]
    simp only [sum_comm (s := range n) (t := univ)]
  have h₈ := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun b _ => hb i b
  rw [←h₅] at h₈
  simp only [e₁]
  linarith only [h₈,hloss']

end
end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Best.rate_total
