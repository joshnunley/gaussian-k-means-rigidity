import JointDualSteps
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {l k : ℕ} {δ β a M e c η K : ℝ} {w z : ι → ℝ}
  {A D P X Z : Matrix ι ι ℝ} {S : ℕ → Matrix ι ι ℝ}

theorem inverse_bound (M : ℝ) (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D ∈ capsule ι M e, D⁻¹ ≤ K • (1 : Matrix ι ι ℝ) := by
  obtain ⟨K,hK⟩ := (capsule_compact (ι := ι) M e).bddAbove_image (f := fun D => Matrix.trace D⁻¹)
    (fun D hD => (trace_limit (inv_limit (g := fun D => D) (L := 𝓝 D) tendsto_id
      (capsule_pos he hD).det_pos.ne')).mono_left nhdsWithin_le_nhds)
  refine ⟨max K 0,le_max_right _ _,fun D hD => ?_⟩
  have hp := capsule_pos he hD
  refine (trace_cap (nonneg_psd.mpr hp.inv.posSemidef)).trans
    (smul_le_smul_of_nonneg_right ((hK ⟨D,hD,rfl⟩).trans (le_max_left _ _)) ?_)
  exact nonneg_psd.mpr PosSemidef.one

theorem inverse_floor (hM : 0 < M) (he : 0 < e) (hD : D ∈ capsule ι M e) :
    M⁻¹ • (1 : Matrix ι ι ℝ) ≤ D⁻¹ := by
  have hp := capsule_pos he hD
  have h₁ : D ≤ M • (1 : Matrix ι ι ℝ) := (trace_cap (nonneg_psd.mpr hD.1)).trans
    (smul_le_smul_of_nonneg_right hD.2.1 (nonneg_psd.mpr PosSemidef.one))
  have h₂ : (M • (1 : Matrix ι ι ℝ))⁻¹ = M⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul,one_mul,smul_smul,inv_mul_cancel₀ hM.ne',one_smul]
  rw [←h₂]
  exact inv_anti hp h₁

omit [DecidableEq ι] in
theorem trace_end (hu : ∀ i, P i i = 1) (ha : 0 ≤ a) (hw : w ∈ simplex ι a) :
    Matrix.trace (wt w (Kmat P)) ≤ 1 := by
  rw [←hw.2]
  refine sum_le_sum fun i _ => ?_
  simp only [Matrix.diag,wt,Kmat,Matrix.of_apply,hu,K_one,mul_one]
  exact mul_le_of_le_one_left (ha.trans (hw.1 i)) (simplex_le ha hw i)

theorem Feas.cur_mono (h : Feas P l A S) (w : ι → ℝ) {j k : ℕ} (hj : j ≤ k) (hk : k ≤ l) :
    cur w S j ≤ cur w S k := wt_mono w (h.le hj hk)

theorem Feas.cur_trace (h : Feas P l A S) (hu : ∀ i, P i i = 1) (ha : 0 ≤ a) (hw : w ∈ simplex ι a)
    (hk : k ≤ l) : Matrix.trace (cur w S k) ≤ 1 := by
  refine (trace_le (h.cur_mono w hk le_rfl)).trans ?_
  rw [cur,h.last]
  exact trace_end hu ha hw

theorem Feas.prec_capsule (h : Feas P l A S) (hδ : 0 < δ) (hu : ∀ i, P i i = 1) (ha : 0 ≤ a)
    (hw : w ∈ simplex ι a) (hA : A ∈ capsule ι M e) (hk : k ≤ l) :
    prec δ A (cur w S) k ∈ capsule ι (M+δ*l) e := by
  have hp := h.prec_pos hδ.le w hk
  refine ⟨hp.posSemidef,?_,?_⟩
  · rw [prec,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_sum,
      smul_eq_mul,smul_eq_mul]
    have h₁ : 0 ≤ ∑ j ∈ range k, Matrix.trace (cur w S j) :=
      sum_nonneg fun j hj => trace_nn (h.cur_nn w ((mem_range.mp hj).le.trans hk))
    have h₂ : (k:ℝ)*Matrix.trace (cur w S k) ≤ l :=
      (mul_le_of_le_one_right (Nat.cast_nonneg k) (h.cur_trace hu ha hw hk)).trans (Nat.cast_le.mpr hk)
    exact add_le_add hA.2.1 (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) hδ.le)
  · refine hA.2.2.trans ?_
    exact (log_le_log_iff h.pos.det_pos hp.det_pos).mp (logdet_mono h.pos (h.base hδ.le w hk))

/-- Uniform control of all minimizers at a fixed final rate. -/
theorem best_uniform (hP : P.PosDef) (hu : ∀ i, P i i = 1) (hβ : 0 < β) (ha : 0 ≤ a) :
    ∃ M e c : ℝ, 0 < M ∧ 0 < e ∧ c < 1 ∧ ∀ (l : ℕ) (δ : ℝ), 0 < δ → 0 < l → δ*l = β →
      ∀ z w A S, Best (simplex ι a) l δ P z w A S →
        (∀ k ≤ l, prec δ A (cur w S) k ∈ capsule ι M e) ∧
        ∀ k < l, ∀ i j, |reach l δ P A (cur w S) k i j| ≤ c := by
  obtain ⟨M,e,he,h₁,h⟩ := sublevel_capsule hP hu hβ ha
  have hM : 0 ≤ M := (trace_nn (nonneg_psd.mpr PosSemidef.one)).trans h₁.2.1
  have hM' : 0 < M+β := by linarith
  refine ⟨M+β,e,1-β⁻¹*(M+β)⁻¹,hM',he,sub_lt_self _ (by positivity),fun l δ hδ hl hb z w A S hB => ?_⟩
  have hA := h l δ hδ hl hb w hB.mem A S hB.feas (hB.path (Feas.const hP hu l))
  have hc : ∀ k ≤ l, prec δ A (cur w S) k ∈ capsule ι (M+β) e := fun k hk => by
    have := hB.feas.prec_capsule hδ hu ha hB.mem hA hk
    rwa [hb] at this
  refine ⟨hc,fun k hk i j => ?_⟩
  have hq := nonneg_psd.mp (hB.reach_nn hδ hP.isHermitian hk)
  have hd (i : ι) : reach l δ P A (cur w S) k i i ≤ 1-β⁻¹*(M+β)⁻¹ := by
    have h₂ := (matPSD (nonneg_psd.mp (sub_nonneg.mpr
      (hB.feas.reach_mono' hδ w (show k ≤ l-1 by omega) (by omega))))).diagonal i
    have h₃ := congrFun (congrFun (hB.feas.reach_last (δ := δ) hl w) i) i
    have h₄ := (matPSD (nonneg_psd.mp (sub_nonneg.mpr
      (inverse_floor hM' he (hc (l-1) (by omega)))))).diagonal i
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,hu,hb] at h₂ h₃ h₄
    have h₅ := mul_le_mul_of_nonneg_left (sub_nonneg.mp h₄) (inv_pos.mpr hβ).le
    linarith only [h₂,h₃,h₅]
  have h₂ := (matPSD hq).entries (matSym hq.isHermitian) i j
  have hn := (matPSD hq).diagonal
  have h₃ := h₂.trans (mul_le_mul (hd i) (hd j) (hn j) ((hn i).trans (hd i)))
  rw [←sq] at h₃
  exact abs_le_of_sq_le_sq h₃ ((hn i).trans (hd i))

omit [DecidableEq ι] in
theorem dual_floor (hw : ∀ i, 0 < w i) (hp : Inside P) (Z : Matrix ι ι ℝ) :
    dual w P Z ≤ dual w 0 Z := by
  have h₀ : Inside (0 : Matrix ι ι ℝ) := fun i j => by simp
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    div_le_div_of_nonneg_left (sq_nonneg _) (h₀.positive hw i j) ?_
  have he : slopeK 0 = scaleK := by simp [slopeK]
  simp only [H,Matrix.of_apply,Matrix.zero_apply,he]
  exact mul_le_mul_of_nonneg_left (slope_floor (hp i j)) (mul_pos (hw i) (hw j)).le

/-- The averaged test controls the test at one layer. -/
theorem Best.close (h : Best (simplex ι a) l δ P z w A S) (hδ : 0 < δ) (hl : δ*l = β)
    (hP : P.PosDef) (ha : 0 ≤ a) (hu : ∀ i, P i i = 1) (hk0 : 0 ≤ K)
    (hK : ∀ k ≤ l, (prec δ A (cur w S) k)⁻¹ ≤ K • 1) {J : ℕ} (hJ : 0 < J) (hJl : J < l)
    (hk : k < l) (hZ : 0 ≤ Z) {j : ℕ} (hj : j ≤ l) (hz : Z ≤ cur w S j) :
    quadratic (prec δ A (cur w S) k)⁻¹ Z ≤ avg l k (fun j => (prec δ A (cur w S) j)⁻¹) Z+
      K^2/J+2*(β/l*J)*(Fintype.card ι*K) := by
  have hp (k : ℕ) (hk : k < l) := (h.feas.prec_pos hδ.le w hk.le).inv
  have hzt : Matrix.trace Z ≤ 1 := (trace_le hz).trans (h.feas.cur_trace hu ha h.mem hj)
  have hZ' := (nonneg_psd.mp hZ).isHermitian
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hd : β/l = δ := by rw [←hl]; field_simp
  have ht : Matrix.trace P = Fintype.card ι := by simp [Matrix.trace,Matrix.diag,hu]
  rw [hd]
  let B := fun j => (prec δ A (cur w S) j)⁻¹
  have hpP : 0 ≤ P := nonneg_psd.mpr hP.posSemidef
  have hq (j : ℕ) (hj : j < l) : 0 ≤ quadratic (B j) Z := quadratic_nn (hp j hj).posSemidef hZ'
  have hq' : quadratic (B k) Z ≤ K^2 :=
    quad_le (nonneg_psd.mpr (hp k hk).posSemidef) hk0 (hK k hk.le) hZ hzt
  have hg (j : ℕ) (hj : k ≤ j) (hjJ : j < J) :
      quadratic (B k) Z ≤ quadratic (B j) Z+2*(δ*J)*(Fintype.card ι*K) := by
    have hjl : j < l := hjJ.trans hJl
    have hdrop := h.feas.inv_drop hδ w (h.reach_nn hδ hP.isHermitian (by omega)) hj hjl
    have hle : B j ≤ B k :=
      inv_anti (h.feas.prec_pos hδ.le w hk.le) (h.feas.incr hδ.le w hj hjl.le)
    have hs : B k-B j ≤ (δ*J) • P := hdrop.trans (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjJ.le) hδ.le) hpP)
    have h₁ := quad_gap (nonneg_psd.mpr (hp j hjl).posSemidef) hle (by positivity) hs hpP hk0
      (hK k hk.le) hZ hzt
    rwa [ht] at h₁
  have hE : 0 ≤ 2*(δ*J)*(Fintype.card ι*K) := by positivity
  exact average (B := B) hJ hJl (hq k hk) hq' hE (fun j _ hj => hq j hj) hg

theorem Best.cur_eq (h : Best (simplex ι a) l δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 < w i) (hk : k < l) :
    G w (reach l δ P A (cur w S) k) = cur w S k := by
  rw [G_wt,←h.path_eq hδ hP hu hw hk]; rfl

theorem Best.edge_next (h : Best (simplex ι a) l δ P z w A S) (hδ : 0 < δ) (hl : δ*l = β)
    (hP : P.PosDef) (ha : 0 < a) (hu : ∀ i, P i i = 1) (hk0 : 0 ≤ K)
    (hM : ∀ k ≤ l, prec δ A (cur w S) k ∈ capsule ι M e)
    (hc : ∀ k < l, ∀ i j, |reach l δ P A (cur w S) k i j| ≤ c)
    (hK : ∀ k ≤ l, (prec δ A (cur w S) k)⁻¹ ≤ K • 1) {J : ℕ} (hJ : 0 < J) (hJl : J < l)
    (hη : K^2/J+2*(β/l*J)*(Fintype.card ι*K) ≤ η) (hk : k+1 < l) :
    Edge a β M e c η w (reach l δ P A (cur w S) k)
      (reach l δ P A (cur w S) (k+1)-reach l δ P A (cur w S) k)
      (prec δ A (cur w S) k) (prec δ A (cur w S) (k+1)) (δ*(k+1)) := by
  have hw : ∀ i, 0 < w i := fun i => ha.trans_le (h.mem.1 i)
  have hk' : k < l := by omega
  have hs := h.feas.reach_step (δ := δ) w hk
  have hne : δ*((k:ℝ)+1) ≠ 0 := by positivity
  have hi : (prec δ A (cur w S) (k+1))⁻¹ = (prec δ A (cur w S) k)⁻¹-
      (δ*((k:ℝ)+1)) • (reach l δ P A (cur w S) (k+1)-reach l δ P A (cur w S) k) := by
    rw [hs,smul_smul,mul_inv_cancel₀ hne,one_smul,sub_sub_cancel]
  have hD := h.feas.prec_pos hδ.le w hk'.le
  have hD' := h.feas.prec_pos hδ.le w hk.le
  have hx := sub_nonneg.mpr (h.feas.reach_mono hδ w hk)
  refine ⟨h.mem,⟨by positivity,?_⟩,nonneg_psd.mp (h.reach_nn hδ hP.isHermitian hk'),
    nonneg_psd.mp hx,hc k hk',?_,hM k hk'.le,hM (k+1) hk.le,hi,?_,?_⟩
  · rw [←hl]
    have : (k:ℝ)+1 ≤ l := by exact_mod_cast hk.le
    exact mul_le_mul_of_nonneg_left this hδ.le
  · rw [add_sub_cancel]; exact hc (k+1) hk
  · rw [add_sub_cancel,h.cur_eq hδ hP hu hw hk,h.cur_eq hδ hP hu hw hk',hs,inv_sub hD hD',
      Matrix.mul_smul,Matrix.smul_mul,prec_succ,add_sub_cancel_left,←prec_succ]
    simp only [Matrix.mul_smul,Matrix.smul_mul]
    rw [smul_smul,inv_mul_cancel₀ hne,one_smul,Matrix.mul_assoc,Matrix.mul_assoc,
      nonsing_inv_mul _ (PosDef.unit hD'),mul_one,←Matrix.mul_assoc,mul_nonsing_inv _ (PosDef.unit hD),
      one_mul]
  · intro Z hZ hz
    rw [add_sub_cancel] at hz ⊢
    rw [h.cur_eq hδ hP hu hw hk,h.cur_eq hδ hP hu hw hk'] at hz
    have hz₁ : Z ≤ cur w S (k+1) := hz.trans (sub_le_self _ (h.feas.cur_nn w hk'.le))
    constructor
    · have h₁ := h.close hδ hl hP ha.le hu hk0 hK hJ hJl hk' hZ hk.le hz₁
      have h₂ := h.test_up hδ hP hu hw hk' hZ hz
      linarith only [h₁,h₂,hη]
    · have h₁ := h.close hδ hl hP ha.le hu hk0 hK hJ hJl hk hZ hk.le hz₁
      have h₂ := h.test_down hδ hP hu hw hk hZ hz₁ (fun j hj => by
        obtain rfl : j = k := by omega
        exact hz)
      linarith only [h₁,h₂,hη]

theorem Best.edge_first (h : Best (simplex ι a) l δ P z w A S) (hδ : 0 < δ) (hl : δ*l = β)
    (hP : P.PosDef) (ha : 0 < a) (hu : ∀ i, P i i = 1) (hk0 : 0 ≤ K) (hcc : c < 1)
    (hM : ∀ k ≤ l, prec δ A (cur w S) k ∈ capsule ι M e)
    (hc : ∀ k < l, ∀ i j, |reach l δ P A (cur w S) k i j| ≤ c)
    (hK : ∀ k ≤ l, (prec δ A (cur w S) k)⁻¹ ≤ K • 1) {J : ℕ} (hJ : 0 < J) (hJl : J < l)
    (hη : K^2/J+2*(β/l*J)*(Fintype.card ι*K) ≤ η) :
    Edge a β M e c η w 0 (reach l δ P A (cur w S) 0) A A 0 := by
  have hw : ∀ i, 0 < w i := fun i => ha.trans_le (h.mem.1 i)
  have hk' : 0 < l := by omega
  have hA : A ∈ capsule ι M e := by simpa using hM 0 (Nat.zero_le l)
  have h₀ : G w (0 : Matrix ι ι ℝ) = 0 := by ext i j; simp [G,grad,K_zero]
  have hb : 0 ≤ β := by rw [←hl]; positivity
  refine ⟨h.mem,⟨le_rfl,hb⟩,PosSemidef.zero,
    nonneg_psd.mp (h.reach_nn hδ hP.isHermitian hk'),fun i j => ?_,?_,hA,hA,by simp,?_,?_⟩
  · rw [Matrix.zero_apply,abs_zero]; exact (abs_nonneg _).trans (hc 0 hk' i i)
  · rw [zero_add]; exact hc 0 hk'
  · rw [zero_add,h₀,sub_zero,h.cur_eq hδ hP hu hw hk',h.initial hδ hk' hP.isHermitian,
      Matrix.mul_assoc,Matrix.mul_assoc,nonsing_inv_mul _ (PosDef.unit h.feas.pos),mul_one,
      ←Matrix.mul_assoc,mul_nonsing_inv _ (PosDef.unit h.feas.pos),one_mul]
  · intro Z hZ hz
    rw [zero_add,h₀,sub_zero,h.cur_eq hδ hP hu hw hk'] at hz
    have h₁ := h.close hδ hl hP ha.le hu hk0 hK hJ hJl hk' hZ (Nat.zero_le l) hz
    have h₂ := h.test_down hδ hP hu hw hk' hZ hz (fun j hj => by omega)
    rw [prec_zero] at h₁
    have h₃ := dual_floor hw (fun i j => (hc 0 hk' i j).trans_lt hcc) Z
    rw [zero_add]
    exact ⟨by linarith only [h₁,h₂,h₃,hη],by linarith only [h₁,h₂,hη]⟩

/-- At a fixed final rate all steps of the minimizers become small. -/
theorem small_steps (hP : P.PosDef) (hu : ∀ i, P i i = 1) (hβ : 0 < β) (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) : ∃ L : ℕ, ∀ (l : ℕ) (δ : ℝ), L ≤ l → 0 < δ → δ*l = β →
      ∀ z w A S, Best (simplex ι a) l δ P z w A S →
        Matrix.trace (reach l δ P A (cur w S) 0) ≤ ε ∧ ∀ k, k+1 < l →
          Matrix.trace (reach l δ P A (cur w S) (k+1)-reach l δ P A (cur w S) k) ≤ ε := by
  obtain ⟨M,e,c,hM,he,hc,h⟩ := best_uniform hP hu hβ ha.le
  obtain ⟨K,hk0,hK⟩ := inverse_bound (ι := ι) M he
  obtain ⟨η,hη,hs⟩ := edge_small (ι := ι) ha hc he β M hε
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*K^2/η)
  have hJ0 : (0:ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  obtain ⟨L,hL⟩ := exists_nat_gt (4*β*J*(Fintype.card ι*K)/η)
  refine ⟨max L (J+1),fun l δ hl hδ hb z w A S hB => ?_⟩
  have hJl : J < l := (le_max_right _ _).trans hl
  have hl0 : (0:ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hLl : (L:ℝ) ≤ l := Nat.cast_le.mpr ((le_max_left _ _).trans hl)
  obtain ⟨hcap,hbox⟩ := h l δ hδ (by omega) hb z w A S hB
  have hinv := fun k hk => hK _ (hcap k hk)
  have herr : K^2/J+2*(β/l*J)*(Fintype.card ι*K) ≤ η := by
    have h₁ : K^2/J ≤ η/2 := by
      rw [div_le_iff₀ hJ0]
      rw [div_lt_iff₀ hη] at hJ
      linarith
    have h₂ : 2*(β/l*J)*(Fintype.card ι*K) ≤ η/2 := by
      have := hL.trans_le hLl
      rw [div_lt_iff₀ hη] at this
      have e : 2*(β/l*J)*(Fintype.card ι*K) = 2*β*J*(Fintype.card ι*K)/l := by ring
      rw [e,div_le_iff₀ hl0]
      linarith
    linarith
  have hJ' : 0 < J := Nat.cast_pos.mp hJ0
  exact ⟨hs _ _ _ _ _ _ (hB.edge_first hδ hb hP ha hu hk0 hc hcap hbox hinv hJ' hJl herr),
    fun k hk => hs _ _ _ _ _ _ (hB.edge_next hδ hb hP ha hu hk0 hcap hbox hinv hJ' hJl herr hk)⟩

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.small_steps
