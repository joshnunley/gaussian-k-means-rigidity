import JointEdgeWalk
import JointCompactUpper
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

/-- The region of block targets with arbitrarily small mass increments. -/
def FineRegion {ι : Type} (P : ι → ι → ℝ) (z : ι → ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∃ r N, ∃ R S : ℕ → ι → Space r, Blocks R S N ∧
    (∀ i j, |gram R N i j - P i j| ≤ h) ∧ (∀ i, z i - gain R S N i ≤ h) ∧ ∀ n i, ‖R n i‖^2 ≤ h

theorem FineRegion.region {ι : Type} {P : ι → ι → ℝ} {z : ι → ℝ} (h : FineRegion P z) : Region P z :=
  fun η hη => by
    obtain ⟨r,N,R,S,h₁,h₂,h₃,_⟩ := h η hη
    exact ⟨r,N,R,S,h₁,h₂,h₃⟩

namespace Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {δ β a ε κ c T e : ℝ} {w z : ι → ℝ}
  {A P : Matrix ι ι ℝ} {S : ℕ → Matrix ι ι ℝ}

local notation "𝐔" => cur w S
local notation "𝐃" => prec δ A (cur w S)
local notation "𝐑" => reach (n+1) δ P A (cur w S)

section
variable (h : Best (simplex ι a) (n+1) δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 < w i)
include h hδ hP

theorem Best.first_edge : 𝐔 0 = 𝐃 0*𝐑 0*𝐃 0 := by
  have hD := h.feas.prec_pos hδ.le w (Nat.zero_le (n+1))
  rw [←h.first_mul hδ hP,Matrix.mul_assoc,nonsing_inv_mul _ (PosDef.unit hD),mul_one]

theorem Best.next_edge {k : ℕ} (hk : k < n) :
    𝐃 (k+1)*(𝐑 (k+1)-𝐑 k)*𝐃 (k+1)-(𝐔 (k+1)-𝐔 k) =
      (δ*((k:ℝ)+1)) • ((𝐔 (k+1)-𝐔 k)*(𝐑 (k+1)-𝐑 k)*𝐃 (k+1)) := by
  have hD := h.feas.prec_pos hδ.le w (show k ≤ n+1 by omega)
  have hD' := h.feas.prec_pos hδ.le w (show k+1 ≤ n+1 by omega)
  have h₁ : 𝐔 (k+1)-𝐔 k = 𝐃 (k+1)*(𝐑 (k+1)-𝐑 k)*𝐃 k := by
    rw [←h.incr_mul hδ hk,Matrix.mul_assoc,nonsing_inv_mul _ (PosDef.unit hD),mul_one]
  have hU : (𝐔 (k+1)-𝐔 k).IsHermitian :=
    (nonneg_psd.mp (h.feas.cur_nn w (show k+1 ≤ n+1 by omega))).isHermitian.sub
      (nonneg_psd.mp (h.feas.cur_nn w (show k ≤ n+1 by omega))).isHermitian
  have hX : (𝐑 (k+1)-𝐑 k).IsHermitian :=
    (h.feas.reach_herm hδ hP.isHermitian w (show k+1 < n+1 by omega)).sub
      (h.feas.reach_herm hδ hP.isHermitian w (show k < n+1 by omega))
  have h₂ : 𝐔 (k+1)-𝐔 k = 𝐃 k*(𝐑 (k+1)-𝐑 k)*𝐃 (k+1) := by
    have := congrArg conjTranspose h₁
    rwa [conjTranspose_mul,conjTranspose_mul,hU.eq,hX.eq,hD.isHermitian.eq,hD'.isHermitian.eq,
      ←Matrix.mul_assoc] at this
  have h₃ : 𝐃 (k+1)-𝐃 k = (δ*((k:ℝ)+1)) • (𝐔 (k+1)-𝐔 k) := by
    rw [prec_succ,add_sub_cancel_left]
  nth_rw 1 [h₂]
  rw [←Matrix.sub_mul,←Matrix.sub_mul,h₃,Matrix.smul_mul,Matrix.smul_mul]

include hu hw

/-- The steps of a minimizer give one long walk. -/
theorem Best.walk (hβ : δ*((n+1:ℕ):ℝ) = β) (hc0 : 0 ≤ c)
    (hM : ∀ k ≤ n+1, 𝐃 k ∈ capsule ι T e) (hc : ∀ k < n+1, ∀ i j, |𝐑 k i j| ≤ c)
    (hs₀ : Matrix.trace (𝐑 0) ≤ ε) (hs : ∀ k < n, Matrix.trace (𝐑 (k+1)-𝐑 k) ≤ ε)
    (hE : ∀ (Q X D : Matrix ι ι ℝ) (r : ℝ),
      r ∈ Set.Icc 0 β → 0 ≤ Q → 0 ≤ X → (∀ i j, |Q i j| ≤ c) → (∀ i j, |(Q+X) i j| ≤ c) →
      D.PosDef → D ∈ capsule ι T e → D*X*D-(G w (Q+X)-G w Q) = r • ((G w (Q+X)-G w Q)*X*D) →
      Matrix.trace X ≤ ε → ∃ g : ι → ℝ, Walk (Fintype.card ι) Q (Q+X) g ∧
        ∀ i, (X*D) i i/w i-κ*Matrix.trace X ≤ g i) {k : ℕ} (hk : k ≤ n) :
    ∃ g : ι → ℝ, FineWalk ε (Fintype.card ι) (0 : Matrix ι ι ℝ) (𝐑 k) g ∧
      ∀ i, flow k 𝐑 𝐃 i/w i-κ*Matrix.trace (𝐑 k) ≤ g i := by
  have hβ0 : 0 ≤ β := by rw [←hβ]; positivity
  induction k with
  | zero =>
    have h₀ : G w (0 : Matrix ι ι ℝ) = 0 := by ext i j; simp [G,grad,K_zero]
    have hU := h.cur_eq hδ hP hu hw (Nat.succ_pos n)
    obtain ⟨g,hg,hg'⟩ := hE 0 (𝐑 0) (𝐃 0) 0 ⟨le_rfl,hβ0⟩ le_rfl
      (h.reach_nn hδ hP.isHermitian (Nat.succ_pos n)) (fun i j => by simpa using hc0)
      (fun i j => by rw [zero_add]; exact hc 0 (Nat.succ_pos n) i j)
      (h.feas.prec_pos hδ.le w (Nat.zero_le _)) (hM 0 (Nat.zero_le _))
      (by rw [zero_add,h₀,sub_zero,hU,zero_smul,sub_eq_zero]; exact (h.first_edge hδ hP).symm) hs₀
    rw [zero_add] at hg
    refine ⟨g,hg.fine fun i => ?_,fun i => ?_⟩
    · have h₁ := entry_trace (nonneg_psd.mp (h.reach_nn hδ hP.isHermitian (Nat.succ_pos n))) i i
      rw [Matrix.zero_apply,sub_zero]
      exact ((le_abs_self _).trans h₁).trans hs₀
    simpa [flow] using hg' i
  | succ k ih =>
    obtain ⟨g,hg,hg'⟩ := ih (by omega)
    have hU := h.cur_eq hδ hP hu hw (show k < n+1 by omega)
    have hU' := h.cur_eq hδ hP hu hw (show k+1 < n+1 by omega)
    have hr : δ*((k:ℝ)+1) ≤ β := by
      rw [←hβ]; refine mul_le_mul_of_nonneg_left ?_ hδ.le
      exact_mod_cast (show k+1 ≤ n+1 by omega)
    obtain ⟨g',hG,hG'⟩ := hE (𝐑 k) (𝐑 (k+1)-𝐑 k) (𝐃 (k+1)) (δ*((k:ℝ)+1)) ⟨by positivity,hr⟩
      (h.reach_nn hδ hP.isHermitian (show k < n+1 by omega))
      (sub_nonneg.mpr (h.feas.reach_mono hδ w (by omega))) (hc k (by omega))
      (fun i j => by rw [add_sub_cancel]; exact hc (k+1) (by omega) i j)
      (h.feas.prec_pos hδ.le w (by omega)) (hM (k+1) (by omega))
      (by rw [add_sub_cancel,hU,hU']; exact h.next_edge hδ hP (by omega)) (hs k (by omega))
    rw [add_sub_cancel] at hG
    have hG₁ : FineWalk ε (Fintype.card ι) (𝐑 k) (𝐑 (k+1)) g' := hG.fine fun i => by
      have h₁ := entry_trace (nonneg_psd.mp (sub_nonneg.mpr
        (h.feas.reach_mono hδ w (show k+1 < n+1 by omega)))) i i
      exact ((le_abs_self _).trans h₁).trans (hs k (by omega))
    refine ⟨g+g',hg.trans hG₁,fun i => ?_⟩
    have h₁ := hg' i
    have h₂ := hG' i
    rw [Matrix.trace_sub] at h₂
    rw [Pi.add_apply]
    have h₃ : flow (k+1) 𝐑 𝐃 i = flow k 𝐑 𝐃 i+((𝐑 (k+1)-𝐑 k)*𝐃 (k+1)) i i := by
      rw [flow,flow,sum_range_succ,add_assoc]
    rw [h₃,add_div]
    linarith only [h₁,h₂]

end

/-- Positive definite targets below the finite comparison are block targets. -/
theorem region_inner [Nonempty ι] (hP : P.PosDef) (hu : ∀ i, P i i = 1) (hy : Below P z) :
    FineRegion P z := by
  intro η hη
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨B,hB0,hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, -B ≤ z i := by
    refine ⟨∑ i, |z i|,sum_nonneg fun i _ => abs_nonneg _,fun i => ?_⟩
    have := single_le_sum (f := fun i => |z i|) (fun i _ => abs_nonneg _) (mem_univ i)
    have := neg_abs_le (z i)
    linarith
  let C := |M|+1+B
  have hC : 0 < C := by positivity
  let a := min (1/(2*m)) (η/(16*m*C))
  have ha : 0 < a := by positivity
  have ha₁ : m*a ≤ 1/2 := by
    have : a ≤ 1/(2*m) := min_le_left _ _
    calc m*a ≤ m*(1/(2*m)) := mul_le_mul_of_nonneg_left this hm.le
      _ = 1/2 := by field_simp
  have ha₂ : a*m*C ≤ η/16 := by
    have : a ≤ η/(16*m*C) := min_le_right _ _
    calc a*m*C = a*(m*C) := by ring
      _ ≤ η/(16*m*C)*(m*C) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = η/16 := by field_simp
  let ρ := min (η/16) (min 1 (η/2)*a/4)
  have hρ : 0 < ρ := by positivity
  obtain ⟨β₀,hβ₀,hrest⟩ := rest_small hP hu ha hρ
  let β := max β₀ (16*m/η)
  have hβ : 0 < β := lt_max_of_lt_left hβ₀
  have hβm : m/β ≤ η/16 := by
    have : 16*m/η ≤ β := le_max_right _ _
    rw [div_le_iff₀ hη] at this
    rw [div_le_iff₀ hβ]; linarith
  obtain ⟨T,e,c,hT,he,hc,hunif⟩ := best_uniform hP hu hβ ha.le
  let κ := min 1 (η/2)/(4*m)
  have hκ : 0 < κ := by positivity
  obtain ⟨ε₁,hε₁,hE⟩ := edge_walk (ι := ι) (e := e) ha hc hβ.le hT.le hκ
  let ε := min (min ε₁ (η/(16*β))) η
  have hε : 0 < ε := by positivity
  have hβε : β*ε ≤ η/16 := by
    calc β*ε ≤ β*(η/(16*β)) := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hβ.le
      _ = η/16 := by field_simp
  obtain ⟨L,hL⟩ := small_steps hP hu hβ ha hε
  let n := L+1
  let δ := β/((n+1:ℕ):ℝ)
  have hδ : 0 < δ := by positivity
  have hδn : δ*((n+1:ℕ):ℝ) = β := div_mul_cancel₀ _ (by positivity)
  have hne : (simplex ι a).Nonempty := by
    refine ⟨fun _ => 1/m,fun i => ?_,?_⟩
    · rw [le_div_iff₀ hm]; linarith
    · rw [sum_const,card_univ,nsmul_eq_mul]; exact mul_one_div_cancel hm.ne'
  obtain ⟨w,A,S,h⟩ := best_exists hP hu hδ (Nat.succ_pos n) ha.le hne z
  have hw : ∀ i, 0 < w i := fun i => ha.trans_le (h.mem.1 i)
  obtain ⟨hcap,hbox⟩ := hunif (n+1) δ hδ (Nat.succ_pos n) hδn z w A S h
  obtain ⟨hs₀,hs⟩ := hL (n+1) δ (by omega) hδ hδn z w A S h
  have hs' : ∀ k < n, Matrix.trace (reach (n+1) δ P A (cur w S) (k+1)-
      reach (n+1) δ P A (cur w S) k) ≤ ε := fun k hk => hs k (by omega)
  have hR := hrest n δ (by omega) hδ (by rw [hδn]; exact le_max_left _ _) z w A S h
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hbox 0 (Nat.succ_pos n) (Classical.arbitrary ι) (Classical.arbitrary ι))
  obtain ⟨g,hg,hg'⟩ := h.walk hδ hP hu hw hδn hc0 hcap hbox (hs₀)
    hs'
    (fun Q X D r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => hE w Q X D r h.mem h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      (h₉.trans ((min_le_left _ _).trans (min_le_left _ _)))) (le_refl n)
  let R := reach (n+1) δ P A (cur w S) n
  have hRP : R ≤ P := h.feas.reach_le hδ w (Nat.lt_succ_self n)
  have hR0 : 0 ≤ R := h.reach_nn hδ hP.isHermitian (Nat.lt_succ_self n)
  have hj : FineWalk ε (Fintype.card ι) R P 0 := Walk.slide hε (matSym (nonneg_psd.mp hR0).isHermitian)
    (matSym hP.isHermitian) (matPSD (nonneg_psd.mp hR0))
    (matPSD (nonneg_psd.mp (sub_nonneg.mpr hRP))) (fun i => (hu i).le)
  obtain ⟨N',X,Y,hbl,hgr,hga,hms⟩ := (hg.trans hj).blocks hu
  refine ⟨Fintype.card ι,N',X,Y,hbl,fun i j => by rw [hgr,sub_self,abs_zero]; exact hη.le,
    fun i => ?_,fun n i => (hms n i).trans (min_le_right _ _)⟩
  let ra := rate n δ P w (reach (n+1) δ P A (cur w S))
  have htr : Matrix.trace R ≤ m := by
    have h₁ := trace_nn (sub_nonneg.mpr hRP)
    have h₂ : Matrix.trace P = m := by
      simp only [Matrix.trace,Matrix.diag_apply,hu,sum_const,card_univ,nsmul_eq_mul,mul_one,m]
    rw [Matrix.trace_sub,h₂] at h₁
    linarith
  have hgain (i : ι) : ra i-min 1 (η/2)/2 ≤ g i := by
    have h₁ := h.rate_le hδ hP hu hw i
    have h₂ := h.rest_nn hδ hP hu hw
    have h₃ := (single_le_sum (f := fun i => rest n w P (reach (n+1) δ P A (cur w S))
      (prec δ A (cur w S)) i) (fun i _ => h₂ i) (mem_univ i)).trans hR
    have h₄ : ra i-min 1 (η/2)/4 ≤ flow n (reach (n+1) δ P A (cur w S)) (prec δ A (cur w S)) i/w i := by
      rw [le_div_iff₀ (hw i),sub_mul]
      have h₅ : ρ ≤ min 1 (η/2)*a/4 := min_le_right _ _
      have h₆ : min 1 (η/2)*a/4 ≤ min 1 (η/2)/4*w i := by
        have := mul_le_mul_of_nonneg_left (h.mem.1 i) (show 0 ≤ min 1 (η/2)/4 by positivity)
        linarith
      have h₇ : ra i*w i = w i*rate n δ P w (reach (n+1) δ P A (cur w S)) i := mul_comm _ _
      linarith
    have h₅ : κ*Matrix.trace R ≤ min 1 (η/2)/4 := by
      calc _ ≤ κ*m := mul_le_mul_of_nonneg_left htr hκ.le
        _ = _ := by unfold κ; field_simp
    have h₆ := hg' i
    change _-κ*Matrix.trace R ≤ _ at h₆
    linarith
  have hcap' (i : ι) : g i ≤ |M| := by
    have h₁ := hbl.ceiling i
    rw [hga,Pi.add_apply,Pi.zero_apply,add_zero] at h₁
    exact h₁.trans (le_abs_self M)
  have hup (i : ι) : ra i-z i ≤ C := by
    have h₁ := hgain i
    have h₂ := hcap' i
    have h₃ := hB i
    have h₄ : min 1 (η/2) ≤ 1 := min_le_left _ _
    unfold C; linarith
  have hcmp := h.compare hδ hP hu hw hy
  have htot := h.rate_total hδ hP hu hw hδn ha.le hε.le hs'
  rw [hδn] at hcmp
  have hbase : -(3*η/32) ≤ ∑ i, (ra i-z i)*w i := by
    have e₁ : ∑ i, (ra i-z i)*w i = ∑ i, w i*ra i-∑ i, w i*z i := by
      rw [←sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have h₁ : ρ ≤ η/16 := min_le_left _ _
    rw [e₁]
    change 2*_ ≤ ∑ i, w i*ra i+_+_+m/β at hcmp
    change _ ≤ ∑ i, w i*ra i at htot
    linarith
  let v : ι → ℝ := fun j => a+(1-m*a)*(if j = i then 1 else 0)
  have hv : v ∈ simplex ι a := by
    refine ⟨fun j => ?_,?_⟩
    · have : 0 ≤ (1-m*a)*(if j = i then (1:ℝ) else 0) :=
        mul_nonneg (by linarith) (by split_ifs <;> norm_num)
      simp only [v]; linarith
    · simp only [v,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,sum_ite_eq',mem_univ,if_true]
      change m*a+(1-m*a)*1 = 1
      ring
  have hv₁ := h.weights hδ hP hu ha hv
  have hv₂ : ∑ j, (ra j-z j)*v j = a*∑ j, (ra j-z j)+(1-m*a)*(ra i-z i) := by
    simp only [v,mul_add,sum_add_distrib]
    congr 1
    · rw [mul_sum]; exact sum_congr rfl fun j _ => mul_comm _ _
    · rw [sum_eq_single i]
      · rw [if_pos rfl]; ring
      · intro j _ hj; rw [if_neg hj]; ring
      · intro hi; exact absurd (mem_univ i) hi
  have hv₃ : ∑ j, (ra j-z j)*(v j-w j) = ∑ j, (ra j-z j)*v j-∑ j, (ra j-z j)*w j := by
    rw [←sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have hv₄ : a*∑ j, (ra j-z j) ≤ η/16 := by
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hup j) ha.le) ?_
    rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]; exact ha₂
  have hfin : -(5*η/32) ≤ (1-m*a)*(ra i-z i) := by
    change 0 ≤ ∑ j, (ra j-z j)*(v j-w j) at hv₁
    rw [hv₃,hv₂] at hv₁
    linarith
  have hlow : -(5*η/16) ≤ ra i-z i := by
    by_contra! hcon
    have h₁ : 1/2 ≤ 1-m*a := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ -(ra i-z i) by linarith)]
  rw [hga,Pi.add_apply,Pi.zero_apply,add_zero]
  have h₁ := hgain i
  have h₂ : min 1 (η/2) ≤ η/2 := min_le_right _ _
  linarith

end Trial.Quad
end Lloyd.Joint
#print axioms Lloyd.Joint.Trial.Quad.region_inner
