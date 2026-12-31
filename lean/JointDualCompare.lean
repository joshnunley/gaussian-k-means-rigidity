import JointDualEnergy
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ} {δ β a ε : ℝ} {w z v : ι → ℝ}
  {A D P R X Z : Matrix ι ι ℝ} {S : ℕ → Matrix ι ι ℝ}

local notation "𝐔" => cur w S
local notation "𝐃" => prec δ A (cur w S)
local notation "𝐑" => reach (n+1) δ P A (cur w S)

omit [DecidableEq ι] in
theorem theta_eq (w : ι → ℝ) (R : Matrix ι ι ℝ) :
    theta w R = Trial.pairing R (G w R)-Xi w R := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem bump_eq (w : ι → ℝ) (Q R : Matrix ι ι ℝ) : Matrix.of (bump w Q R) = G w R-G w Q := rfl

theorem layer_le {B : Matrix ι ι ℝ} {b : ℝ} (hA : A.PosDef) (hb : 0 < b) (Q R : Matrix ι ι ℝ)
    (h : G w Q ≤ G w R) (hB : B = A+b • Matrix.of (bump w Q R)) :
    stoppedCost w b Q R A B ≤ Matrix.trace (A⁻¹*(G w R-G w Q))-b*(theta w R-theta w Q) := by
  have hle : A ≤ B := by
    rw [hB,bump_eq]; exact le_add_of_nonneg_right (smul_nonneg hb.le (sub_nonneg.mpr h))
  have h₁ := (logdet_bounds hA hle).2
  have h₂ : B-A = b • (G w R-G w Q) := by rw [hB,add_sub_cancel_left]; rfl
  rw [h₂,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at h₁
  have h₃ : stoppedCost w b Q R A B = (log B.det-log A.det)/b-b*(theta w R-theta w Q) := if_neg hb.ne'
  rw [h₃]
  refine sub_le_sub_right ?_ _
  rw [div_le_iff₀ hb]
  linarith only [h₁]

omit [DecidableEq ι] in
theorem bump_psd {Q R : Matrix ι ι ℝ} (h : G w Q ≤ G w R) :
    Sym (bump w Q R) ∧ PSD (bump w Q R) := by
  have := nonneg_psd.mp (sub_nonneg.mpr h)
  exact ⟨matSym this.isHermitian,matPSD this⟩

section
/-- All bounds of the finite comparison hold for the target. -/
def Below (P : Matrix ι ι ℝ) (z : ι → ℝ) : Prop :=
  ∀ (w : ι → ℝ) (a : ℝ) (A : Matrix ι ι ℝ) (r : ℝ), Plan w a P A r → (∀ i, 0 ≤ w i) →
    0 < ∑ i, w i → 2*∑ i, w i*z i ≤ pairing P A+r

theorem Below.of_persistent {P : Matrix ι ι ℝ} {N d : ℕ → ℕ} (hr : Regime N d)
    (hy : Persistent N d P z) : Below P z := fun _ _ _ _ hp hw hs => hp.upper hw hs hr hy

theorem Below.mix {P : Matrix ι ι ℝ} {y : ι → ℝ} (h : Below P z) (h' : Below P y) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) : Below P (fun i => s*z i+t*y i) := by
  intro w b A r hp hw hw'
  have h₁ := mul_le_mul_of_nonneg_left (h w b A r hp hw hw') hs
  have h₂ := mul_le_mul_of_nonneg_left (h' w b A r hp hw hw') ht
  have h₃ : 2*∑ i, w i*(s*z i+t*y i) = s*(2*∑ i, w i*z i)+t*(2*∑ i, w i*y i) := by
    simp only [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h₄ : s*(pairing P A+r)+t*(pairing P A+r) = pairing P A+r := by rw [←add_mul,hst,one_mul]
  linarith

variable (h : Best (simplex ι a) (n+1) δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 < w i)
include h hδ hP hu hw

/-- The comparison along the path of the minimizer. -/
theorem Best.plan (hk : k ≤ n) : ∃ r, Plan w (δ*k) (𝐑 k) (𝐃 k) r ∧
    r ≤ Matrix.trace (A⁻¹*𝐔 0)+∑ j ∈ range k, Matrix.trace ((𝐃 j)⁻¹*(𝐔 (j+1)-𝐔 j))-
      δ*∑ j ∈ range k, ((j:ℝ)+1)*(theta w (𝐑 (j+1))-theta w (𝐑 j)) := by
  have hc (k : ℕ) (hk : k ≤ n) := h.cur_eq hδ hP hu hw (show k < n+1 by omega)
  have hb (k : ℕ) (hk : k ≤ n) := h.reach_bound hδ hP.isHermitian hu (show k < n+1 by omega)
  induction k with
  | zero =>
    have hz : G w (0 : Matrix ι ι ℝ) = 0 := by ext i j; simp [G,grad,K_zero]
    have hle : G w (0 : Matrix ι ι ℝ) ≤ G w (𝐑 0) := by
      rw [hz,hc 0 hk]; exact h.feas.cur_nn w (Nat.zero_le _)
    have hp := (Plan.start w h.feas.pos).push (R := 𝐑 0) (b := 0) le_rfl (hb 0 hk)
      (bump_psd hle).1 (bump_psd hle).2 (B := A) (by rw [zero_smul,add_zero])
    refine ⟨_,by simpa using hp,?_⟩
    have h₁ : Matrix.of (bump w 0 (𝐑 0)) = 𝐔 0 :=
      (bump_eq w 0 (𝐑 0)).trans (by rw [hz,sub_zero,hc 0 hk])
    have h₂ : stoppedCost w 0 0 (𝐑 0) A A = Matrix.trace (A⁻¹*𝐔 0) :=
      (if_pos rfl).trans (by rw [h₁])
    simp [h₂]
  | succ k ih =>
    obtain ⟨r,hr,hr'⟩ := ih (by omega)
    have hle : G w (𝐑 k) ≤ G w (𝐑 (k+1)) := by
      rw [hc k (by omega),hc (k+1) hk]; exact h.feas.cur_mono w (Nat.le_succ k) (by omega)
    have hB : 𝐃 (k+1) = 𝐃 k+(δ*((k+1:ℕ):ℝ)) • Matrix.of (bump w (𝐑 k) (𝐑 (k+1))) := by
      rw [bump_eq,hc k (by omega),hc (k+1) hk,prec_succ,Nat.cast_succ]
    have hp := hr.push (R := 𝐑 (k+1)) (b := δ*((k+1:ℕ):ℝ))
      (mul_le_mul_of_nonneg_left (by push_cast; linarith) hδ.le) (hb (k+1) hk)
      (bump_psd hle).1 (bump_psd hle).2 hB
    refine ⟨_,hp,?_⟩
    have h₁ := layer_le (h.feas.prec_pos hδ.le w (show k ≤ n+1 by omega))
      (show 0 < δ*((k+1:ℕ):ℝ) by positivity) (𝐑 k) (𝐑 (k+1)) hle hB
    rw [hc k (by omega),hc (k+1) hk] at h₁
    rw [sum_range_succ,sum_range_succ,mul_add]
    push_cast at h₁ ⊢
    linarith only [hr',h₁]

omit hw hP hu in
/-- Summation by parts for the missing covariance. -/
theorem Best.missing : δ*∑ j ∈ range (n+1), Matrix.trace ((P-𝐑 j)*𝐔 j) =
    Matrix.trace (A⁻¹*𝐔 0)-Fintype.card ι/(δ*((n+1:ℕ):ℝ))+Matrix.trace ((P-𝐑 0)*A) := by
  have h₁ := regroup (l := n+1) (fun k => (𝐃 k)⁻¹) 𝐔 A hδ.ne' (Nat.succ_pos n)
  have ht (j : ℕ) : tail (n+1) (fun k => (𝐃 k)⁻¹) j = δ • (P-𝐑 j) := by
    rw [reach,sub_sub_cancel,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
  have hm (k : ℕ) (hk : k ≤ n+1) : Matrix.trace ((𝐃 k)⁻¹*𝐃 k) = Fintype.card ι := by
    rw [nonsing_inv_mul _ (PosDef.unit (h.feas.prec_pos hδ.le w hk)),Matrix.trace_one]
  have hc : ∑ k ∈ Ico 1 (n+1), coef k*Matrix.trace ((𝐃 k)⁻¹*𝐃 k) =
      (1-1/((n+1:ℕ):ℝ))*Fintype.card ι := by
    rw [←sum_coef (Nat.succ_pos n),sum_mul]
    exact sum_congr rfl fun k hk => by rw [hm k (mem_Ico.mp hk).2.le]
  have h₀ := hm 0 (Nat.zero_le _)
  simp only [prec_zero] at h₁ h₀
  rw [hc,h₀] at h₁
  have h₂ : δ⁻¹*((1-1/((n+1:ℕ):ℝ))*Fintype.card ι) =
      δ⁻¹*Fintype.card ι-Fintype.card ι/(δ*((n+1:ℕ):ℝ)) := by
    have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    have hd := hδ.ne'
    field_simp
  rw [h₂] at h₁
  simp only [ht,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,←mul_sum] at h₁
  rw [←mul_assoc δ⁻¹,inv_mul_cancel₀ hδ.ne',one_mul] at h₁
  linarith only [h₁]

/-- Weak duality in terms of the weight derivative. -/
theorem Best.compare (hy : Below P z) :
    2*∑ i, w i*z i ≤ ∑ i, w i*rate n δ P w 𝐑 i+∑ i, flow n 𝐑 𝐃 i+∑ i, rest n w P 𝐑 𝐃 i+
      Fintype.card ι/(δ*((n+1:ℕ):ℝ)) := by
  obtain ⟨r,hp,hr'⟩ := h.plan hδ hP hu hw le_rfl
  have hc (k : ℕ) (hk : k ≤ n) := h.cur_eq hδ hP hu hw (show k < n+1 by omega)
  have hl : G w P = 𝐔 (n+1) := by rw [G_wt,cur,h.feas.last]
  have hle : G w (𝐑 n) ≤ G w P := by
    rw [hc n le_rfl,hl]; exact h.feas.cur_mono w (Nat.le_succ n) le_rfl
  have hB : 𝐃 (n+1) = 𝐃 n+(δ*((n+1:ℕ):ℝ)) • Matrix.of (bump w (𝐑 n) P) := by
    rw [bump_eq,hc n le_rfl,hl,prec_succ,Nat.cast_succ]
  have hp' := hp.push (R := P) (b := δ*((n+1:ℕ):ℝ))
    (mul_le_mul_of_nonneg_left (by push_cast; linarith) hδ.le) (corr_bound hP.posSemidef hu)
    (bump_psd hle).1 (bump_psd hle).2 hB
  have h₁ := layer_le (h.feas.prec_pos hδ.le w (show n ≤ n+1 by omega))
    (show 0 < δ*((n+1:ℕ):ℝ) by positivity) (𝐑 n) P hle hB
  rw [hc n le_rfl,hl] at h₁
  have h₂ := hy _ _ _ _ hp' (fun i => (hw i).le) (by rw [h.mem.2]; exact one_pos)
  have hUh (k : ℕ) (hk : k ≤ n+1) := (nonneg_psd.mp (h.feas.cur_nn w hk)).isHermitian
  have hBh (k : ℕ) (hk : k ≤ n+1) := (h.feas.prec_pos hδ.le w hk).inv.isHermitian
  have e₁ : ∑ i, flow n 𝐑 𝐃 i = Matrix.trace (A⁻¹*𝐔 0)+
      ∑ j ∈ range n, Matrix.trace ((𝐃 j)⁻¹*(𝐔 (j+1)-𝐔 j)) := by
    simp only [h.flow_eq hδ hP,sum_add_distrib]
    rw [sum_comm (s := univ) (t := range n)]
    congr 1
    · rw [Matrix.trace_mul_comm,←pair_trace _ h.feas.pos.inv.isHermitian]
      simp only [prec_zero]; rfl
    · refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.mp hj
      rw [Matrix.trace_mul_comm,←pair_trace _ (hBh j (by omega))]
      rfl
  have e₂ : ∑ i, rest n w P 𝐑 𝐃 i = Matrix.trace ((𝐃 n)⁻¹*(𝐔 (n+1)-𝐔 n)) := by
    rw [Matrix.trace_mul_comm,←pair_trace _ (hBh n (by omega))]
    refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
    rw [Matrix.sub_apply,h.gap_apply hδ hP hu hw]
  have e₃ : Trial.pairing P (𝐃 (n+1)) = Matrix.trace (P*A)+
      δ*∑ j ∈ range (n+1), (Trial.pairing P (𝐔 (n+1))-Matrix.trace (P*𝐔 j)) := by
    rw [pair_trace _ (h.feas.prec_pos hδ.le w le_rfl).isHermitian,pair_trace _ (hUh _ le_rfl),prec,
      Matrix.mul_add,Matrix.trace_add,Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sub,Matrix.trace_sub,
      Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sum,Matrix.trace_sum,sum_sub_distrib,sum_const,
      card_range,nsmul_eq_mul]
    simp only [smul_eq_mul]
  have e₄ : ∑ i, w i*rate n δ P w 𝐑 i = δ*∑ j ∈ range (n+1), (Xi w P-Xi w (𝐑 j)) := by
    simp only [rate,Xi,mul_sum,←sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
  have e₅ (j : ℕ) (hj : j ∈ range (n+1)) : theta w P-theta w (𝐑 j) =
      Trial.pairing P (𝐔 (n+1))-Matrix.trace (𝐑 j*𝐔 j)-(Xi w P-Xi w (𝐑 j)) := by
    have hj := mem_range.mp hj
    rw [theta_eq,theta_eq,hl,h.cur_eq hδ hP hu hw hj,pair_trace (𝐑 j) (hUh j hj.le)]
    ring
  have e₆ := h.missing hδ
  have e₇ := abel_last (fun j => theta w (𝐑 j)) (theta w P) n
  rw [sum_congr rfl e₅] at e₇
  have e₈ : Matrix.trace (𝐑 0*A) = Matrix.trace (A⁻¹*𝐔 0) := by
    have := h.first_mul hδ hP
    rw [prec_zero] at this
    rw [Matrix.trace_mul_comm,←this,Matrix.trace_mul_comm]
  rw [e₁,e₂,e₄]
  have s₃ : ∑ j ∈ range (n+1), (Trial.pairing P (𝐔 (n+1))-Matrix.trace (P*𝐔 j)) =
      ((n+1:ℕ):ℝ)*Trial.pairing P (𝐔 (n+1))-∑ j ∈ range (n+1), Matrix.trace (P*𝐔 j) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have s₆ : ∑ j ∈ range (n+1), Matrix.trace ((P-𝐑 j)*𝐔 j) =
      ∑ j ∈ range (n+1), Matrix.trace (P*𝐔 j)-∑ j ∈ range (n+1), Matrix.trace (𝐑 j*𝐔 j) := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [Matrix.sub_mul,Matrix.trace_sub]
  have s₇ : ∑ j ∈ range (n+1), (Trial.pairing P (𝐔 (n+1))-Matrix.trace (𝐑 j*𝐔 j)-(Xi w P-Xi w (𝐑 j))) =
      ((n+1:ℕ):ℝ)*Trial.pairing P (𝐔 (n+1))-∑ j ∈ range (n+1), Matrix.trace (𝐑 j*𝐔 j)-
        ∑ j ∈ range (n+1), (Xi w P-Xi w (𝐑 j)) := by
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [s₃] at e₃
  rw [s₆,Matrix.sub_mul,Matrix.trace_sub,e₈] at e₆
  rw [s₇] at e₇
  have e₉ := congrArg (δ*·) e₇
  rw [e₃] at h₂
  rw [mul_add] at e₉
  rw [Nat.cast_succ] at h₁ h₂ e₆ e₉ ⊢
  linarith only [h₂,h₁,hr',e₆,e₉]

end
end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Best.compare
