import JointDualFirst
open Real Finset Matrix Filter Topology
open scoped MatrixOrder
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {δ β a : ℝ} {w z : ι → ℝ}
  {A P Q R T V : Matrix ι ι ℝ} {S : ℕ → Matrix ι ι ℝ} {W : Set (ι → ℝ)}

/-- Weights on the simplex bounded below. -/
def simplex (ι : Type) [Fintype ι] (a : ℝ) : Set (ι → ℝ) := {w | (∀ i, a ≤ w i) ∧ ∑ i, w i = 1}

omit [DecidableEq ι] in
theorem simplex_le (ha : 0 ≤ a) (hw : w ∈ simplex ι a) (i : ι) : w i ≤ 1 := by
  rw [←hw.2]
  exact single_le_sum (f := w) (fun i _ => ha.trans (hw.1 i)) (mem_univ i)

omit [DecidableEq ι] in
theorem simplex_compact (ha : 0 ≤ a) : IsCompact (simplex ι a) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0:ℝ)) (b := 1)) ?_ ?_
  · refine IsClosed.inter ?_ ?_
    · change IsClosed {w : ι → ℝ | ∀ i, a ≤ w i}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · exact fun w hw i _ => ⟨ha.trans (hw.1 i),simplex_le ha hw i⟩

/-- Positive matrices with bounded trace and determinant bounded below. -/
def capsule (ι : Type) [Fintype ι] [DecidableEq ι] (M e : ℝ) : Set (Matrix ι ι ℝ) :=
  {A | A.PosSemidef ∧ Matrix.trace A ≤ M ∧ e ≤ A.det}

omit [DecidableEq ι] in
theorem psd_closed : IsClosed {A : Matrix ι ι ℝ | A.PosSemidef} := by
  refine isClosed_iff_forall_filter.mpr fun A F hF hs hA => ?_
  exact psd_limit (p := id) (L := F) hA (hs (mem_principal_self _))

omit [Fintype ι] [DecidableEq ι] in
theorem box_compact (M : ℝ) : IsCompact {A : Matrix ι ι ℝ | ∀ i j, |A i j| ≤ M} := by
  have h := isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι =>
    isCompact_Icc (a := -M) (b := M)
  refine h.of_isClosed_subset ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (continuous_id.matrix_elem i j).abs continuous_const
  · exact fun A hA i _ j _ => abs_le.mp (hA i j)

theorem capsule_compact (M e : ℝ) : IsCompact (capsule ι M e) := by
  refine (box_compact M).of_isClosed_subset ?_ ?_
  · exact psd_closed.inter ((isClosed_le continuous_id.matrix_trace continuous_const).inter
      (isClosed_le continuous_const continuous_id.matrix_det))
  · exact fun A hA i j => (entry_trace hA.1 i j).trans hA.2.1

theorem capsule_pos {M e : ℝ} (he : 0 < e) (hA : A ∈ capsule ι M e) : A.PosDef :=
  hA.1.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (he.trans_le hA.2.2).ne'))

theorem logdet_trace (h : A.PosDef) {s : ℝ} (hs : 0 < s) :
    log A.det ≤ s*Matrix.trace A+Fintype.card ι*|log s| := by
  have hd := h.isHermitian.det_eq_prod_eigenvalues
  have ht := h.isHermitian.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id,id] at hd ht
  rw [hd,ht,log_prod (fun i _ => (h.eigenvalues_pos i).ne'),mul_sum,Fintype.card_eq_sum_ones,
    Nat.cast_sum,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hp := h.eigenvalues_pos i
  have := log_le_sub_one_of_pos (mul_pos hs hp)
  rw [log_mul hs.ne' hp.ne'] at this
  rw [Nat.cast_one,one_mul]
  linarith only [this,neg_le_abs (log s)]

/-- Sublevel sets of the bound are compact in the precision. -/
theorem coercive (hP : P.PosDef) (hβ : 0 < β) (C : ℝ) : ∃ M e : ℝ, 0 < e ∧
    ∀ A : Matrix ι ι ℝ, A.PosDef → Matrix.trace (P*A)-β⁻¹*log A.det ≤ C → A ∈ capsule ι M e := by
  obtain ⟨c,hc,hl⟩ := floor hP
  let s := c*β/2
  have hs : 0 < s := by positivity
  refine ⟨2/c*(C+β⁻¹*(Fintype.card ι*|log s|)),exp (-(β*C)),exp_pos _,fun A hA h => ?_⟩
  have h₁ : c*Matrix.trace A ≤ Matrix.trace (P*A) := by
    have := trace_mono_left (nonneg_psd.mpr hA.posSemidef) hl
    rwa [Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul] at this
  have ht := hA.posSemidef.trace_nonneg
  refine ⟨hA.posSemidef,?_,?_⟩
  · have h₂ := mul_le_mul_of_nonneg_left (logdet_trace hA hs) (inv_pos.mpr hβ).le
    have h₃ : β⁻¹*(s*Matrix.trace A) = c/2*Matrix.trace A := by unfold s; field_simp
    rw [mul_add,h₃] at h₂
    have h₄ : c/2*Matrix.trace A ≤ C+β⁻¹*(Fintype.card ι*|log s|) := by linarith only [h,h₁,h₂]
    calc Matrix.trace A = 2/c*(c/2*Matrix.trace A) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)
  · rw [←le_log_iff_exp_le hA.det_pos]
    have h₂ : -C ≤ β⁻¹*log A.det := by linarith only [h,h₁,mul_nonneg hc.le ht]
    calc -(β*C) = β*(-C) := by ring
      _ ≤ β*(β⁻¹*log A.det) := mul_le_mul_of_nonneg_left h₂ hβ.le
      _ = _ := by field_simp

theorem sum_coef (hl : 0 < l) : ∑ k ∈ Ico 1 l, coef k = 1-1/(l:ℝ) := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn,ih,coef_split hn]
    push_cast; ring

omit [DecidableEq ι] in
theorem psum_nn (hw : ∀ i, 0 ≤ w i) (S : Matrix ι ι ℝ) : 0 ≤ psum w S :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) (psi_nn _)

theorem scaleK_le : scaleK ≤ 1 := by
  rw [scaleK,div_le_one pi_pos]; exact two_le_pi

theorem psi_le {s : ℝ} (hs : |s| ≤ 1) : psi s ≤ 1 := by
  have h := abs_le.mp hs
  have hp := pi_pos
  have hc : 0 ≤ cos (π/2*s) := cos_nonneg_of_mem_Icc ⟨by nlinarith,by nlinarith⟩
  unfold psi
  nlinarith [scaleK_le,scaleK_pos]

omit [DecidableEq ι] in
theorem psum_le (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {S : Matrix ι ι ℝ}
    (h : ∀ i j, |S i j| ≤ 1) : psum w S ≤ 1 := by
  calc psum w S ≤ ∑ i, ∑ j, w i*w j := sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_of_le_one_right (mul_nonneg (hw i) (hw j)) (psi_le (h i j))
    _ = 1 := by simp only [←mul_sum,hs,mul_one]

theorem value_lower (h : Feas P l A S) (hδ : 0 < δ) (hl : 0 < l) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Matrix.trace (P*A)-(δ*l)⁻¹*log A.det-δ*l ≤ value l δ P w A S := by
  have h₁ := trace_mono (nonneg_psd.mpr hP.posSemidef) (h.base hδ.le w le_rfl)
  have h₂ : 0 ≤ Matrix.trace (A⁻¹*cur w S 0) :=
    trace_prod_nn h.pos.inv.posSemidef (nonneg_psd.mp (h.cur_nn w (Nat.zero_le l)))
  have h₃ : (1-1/(l:ℝ))*log A.det ≤
      ∑ k ∈ Ico 1 l, coef k*log (prec δ A (cur w S) k).det := by
    rw [←sum_coef hl,sum_mul]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (logdet_mono h.pos (h.base hδ.le w (mem_Ico.mp hk).2.le)) (coef_nn k)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (inv_pos.mpr hδ).le
  have h₅ : δ⁻¹*((1-1/(l:ℝ))*log A.det) = δ⁻¹*log A.det-(δ*l)⁻¹*log A.det := by
    rw [mul_inv]; ring
  have h₆ := mul_le_mul_of_nonneg_left (psum_le hw hs (h.bound hu le_rfl))
    (mul_nonneg hδ.le (Nat.cast_nonneg l))
  have h₇ : 0 ≤ δ*∑ k ∈ range l, psum w (S k) :=
    mul_nonneg hδ.le (sum_nonneg fun k _ => psum_nn hw _)
  unfold value total logPart
  linarith only [h₁,h₂,h₄,h₅,h₆,h₇]

theorem Feas.const (hP : P.PosDef) (hu : ∀ i, P i i = 1) (l : ℕ) : Feas P l 1 (fun _ => Kmat P) :=
  ⟨PosDef.one,Kmat_nn (nonneg_psd.mpr hP.posSemidef) fun i => (hu i).le,fun _ _ => le_rfl,rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem prec_const (δ : ℝ) (A U : Matrix ι ι ℝ) (k : ℕ) : prec δ A (fun _ => U) k = A := by
  rw [prec,sum_const,card_range,Nat.cast_smul_eq_nsmul,sub_self,smul_zero,add_zero]

theorem value_const (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (l : ℕ) (δ : ℝ) :
    value l δ P w 1 (fun _ => Kmat P) ≤ Fintype.card ι+1 := by
  have h₁ : Matrix.trace P = Fintype.card ι := by
    simp [Matrix.trace,Matrix.diag,hu]
  have h₂ : Matrix.trace (wt w (Kmat P)) ≤ 1 := by
    rw [←hs]
    refine sum_le_sum fun i _ => ?_
    have : w i ≤ 1 := by
      rw [←hs]; exact single_le_sum (f := w) (fun i _ => hw i) (mem_univ i)
    simp only [Matrix.diag,wt,Kmat,Matrix.of_apply,hu,K_one,mul_one]
    exact mul_le_of_le_one_left (hw i) this
  have h₃ : (cur w fun _ => Kmat P) = fun _ => wt w (Kmat P) := rfl
  simp only [value,total,logPart,h₃,prec_const,mul_one,h₁,inv_one,one_mul,Matrix.det_one,log_one,
    mul_zero,sum_const_zero,sum_const,card_range,nsmul_eq_mul]
  linarith only [h₂]

variable {α : Type} {L : Filter α}

omit [Fintype ι] [DecidableEq ι] in
theorem cur_limit {w' : α → ι → ℝ} {S' : α → ℕ → Matrix ι ι ℝ} (hw : Tendsto w' L (𝓝 w))
    (hS : ∀ k, Tendsto (fun s => S' s k) L (𝓝 (S k))) (k : ℕ) :
    Tendsto (fun s => cur (w' s) (S' s) k) L (𝓝 (cur w S k)) := by
  have h := tendsto_pi_nhds.mp hw
  exact entry_limit.mpr fun i j => ((h i).mul (h j)).mul (entry_limit.mp (hS k) i j)

omit [Fintype ι] [DecidableEq ι] in
theorem prec_limit {A' : α → Matrix ι ι ℝ} {U : ℕ → Matrix ι ι ℝ} {U' : α → ℕ → Matrix ι ι ℝ}
    (hA : Tendsto A' L (𝓝 A)) (hU : ∀ k, Tendsto (fun s => U' s k) L (𝓝 (U k))) (δ : ℝ) (k : ℕ) :
    Tendsto (fun s => prec δ (A' s) (U' s) k) L (𝓝 (prec δ A U k)) :=
  hA.add ((((hU k).const_smul (k:ℝ)).sub (tendsto_finsetSum _ fun j _ => hU j)).const_smul δ)

omit [DecidableEq ι] in
theorem trace_limit {A' : α → Matrix ι ι ℝ} (hA : Tendsto A' L (𝓝 A)) :
    Tendsto (fun s => Matrix.trace (A' s)) L (𝓝 (Matrix.trace A)) :=
  (continuous_id.matrix_trace.tendsto A).comp hA

theorem det_limit {A' : α → Matrix ι ι ℝ} (hA : Tendsto A' L (𝓝 A)) :
    Tendsto (fun s => (A' s).det) L (𝓝 A.det) := (continuous_id.matrix_det.tendsto A).comp hA

theorem value_limit {w' : α → ι → ℝ} {A' : α → Matrix ι ι ℝ} {S' : α → ℕ → Matrix ι ι ℝ}
    (hw : Tendsto w' L (𝓝 w)) (hA : Tendsto A' L (𝓝 A))
    (hS : ∀ k, Tendsto (fun s => S' s k) L (𝓝 (S k))) (hl : 0 < l)
    (h : ∀ k < l, (prec δ A (cur w S) k).det ≠ 0) :
    Tendsto (fun s => value l δ P (w' s) (A' s) (S' s)) L (𝓝 (value l δ P w A S)) := by
  have hU := cur_limit hw hS
  have hD := prec_limit hA hU δ
  have h₀ : A.det ≠ 0 := by simpa using h 0 hl
  have hp (k : ℕ) : Tendsto (fun s => psum (w' s) (S' s k)) L (𝓝 (psum w (S k))) := by
    have h := tendsto_pi_nhds.mp hw
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((h i).mul (h j)).mul ((psi_cont.tendsto _).comp (entry_limit.mp (hS k) i j))
  have h₁ := trace_limit ((tendsto_const_nhds (x := P)).mul (hD l))
  have h₂ := trace_limit ((inv_limit hA h₀).mul (hU 0))
  have h₃ := ((det_limit hA).log h₀).const_mul δ⁻¹
  have h₄ := (tendsto_finsetSum (Ico 1 l) fun k hk =>
    ((det_limit (hD k)).log (h k (mem_Ico.mp hk).2)).const_mul (coef k)).const_mul δ⁻¹
  exact ((h₁.add ((h₂.sub h₃).add h₄)).sub ((hp l).const_mul (δ*l))).add
    ((tendsto_finsetSum (range l) fun k _ => hp k).const_mul δ)

omit [Fintype ι] [DecidableEq ι] in
theorem prec_congr {U V : ℕ → Matrix ι ι ℝ} (h : ∀ k ≤ l, U k = V k) {k : ℕ} (hk : k ≤ l) :
    prec δ A U k = prec δ A V k := by
  rw [prec,prec,h k hk,sum_congr rfl fun j hj => h j ((mem_range.mp hj).le.trans hk)]

theorem value_congr {T : ℕ → Matrix ι ι ℝ} (h : ∀ k ≤ l, S k = T k) :
    value l δ P w A S = value l δ P w A T := by
  have hc : ∀ k ≤ l, cur w S k = cur w T k := fun k hk => congrArg (wt w) (h k hk)
  have h₁ : ∑ k ∈ Ico 1 l, coef k*log (prec δ A (cur w S) k).det =
      ∑ k ∈ Ico 1 l, coef k*log (prec δ A (cur w T) k).det :=
    sum_congr rfl fun k hk => by rw [prec_congr hc (mem_Ico.mp hk).2.le]
  have h₂ : ∑ k ∈ range l, psum w (S k) = ∑ k ∈ range l, psum w (T k) :=
    sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk).le]
  rw [value,value,total,total,logPart,logPart,prec_congr hc le_rfl,hc 0 (Nat.zero_le l),h l le_rfl,h₁,h₂]

/-- Increasing paths of sign correlations, constant from the end on. -/
def paths (P : Matrix ι ι ℝ) (l : ℕ) : Set (ℕ → Matrix ι ι ℝ) :=
  {S | 0 ≤ S 0 ∧ (∀ k < l, S k ≤ S (k+1)) ∧ ∀ k, l ≤ k → S k = Kmat P}

theorem paths_compact (hu : ∀ i, P i i = 1) (l : ℕ) : IsCompact (paths P l) := by
  refine (isCompact_univ_pi fun _ : ℕ => box_compact (ι := ι) 1).of_isClosed_subset ?_ ?_
  · have hc (k : ℕ) : Continuous fun S : ℕ → Matrix ι ι ℝ => S k := continuous_apply k
    have hle (j k : ℕ) : IsClosed {S : ℕ → Matrix ι ι ℝ | S j ≤ S k} := by
      have : {S : ℕ → Matrix ι ι ℝ | S j ≤ S k} = (fun S => S k-S j) ⁻¹' {A | A.PosSemidef} := by
        ext S; rw [Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_ofPred_eq,←nonneg_psd,sub_nonneg]
      rw [this]
      exact psd_closed.preimage ((hc k).sub (hc j))
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · have : {S : ℕ → Matrix ι ι ℝ | 0 ≤ S 0} = (fun S => S 0) ⁻¹' {A | A.PosSemidef} := by
        ext S; rw [Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_ofPred_eq,←nonneg_psd]
      change IsClosed {S : ℕ → Matrix ι ι ℝ | 0 ≤ S 0}
      rw [this]
      exact psd_closed.preimage (hc 0)
    · change IsClosed {S : ℕ → Matrix ι ι ℝ | ∀ k < l, S k ≤ S (k+1)}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ => hle k (k+1)
    · change IsClosed {S : ℕ → Matrix ι ι ℝ | ∀ k, l ≤ k → S k = Kmat P}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (hc k) continuous_const
  · intro S hS k _ i j
    have hf : Feas P l 1 S := ⟨PosDef.one,hS.1,hS.2.1,hS.2.2 l le_rfl⟩
    rcases le_total k l with hk|hk
    · exact hf.bound hu hk i j
    · rw [hS.2.2 k hk,←hS.2.2 l le_rfl]
      exact hf.bound hu le_rfl i j

theorem sublevel_capsule (hP : P.PosDef) (hu : ∀ i, P i i = 1) (hβ : 0 < β) (ha : 0 ≤ a) :
    ∃ M e : ℝ, 0 < e ∧ (1 : Matrix ι ι ℝ) ∈ capsule ι M e ∧ ∀ (l : ℕ) (δ : ℝ), 0 < δ → 0 < l → δ*l = β →
      ∀ w ∈ simplex ι a, ∀ A S, Feas P l A S →
        value l δ P w A S ≤ value l δ P w 1 (fun _ => Kmat P) → A ∈ capsule ι M e := by
  obtain ⟨M,e,he,h⟩ := coercive hP hβ (Fintype.card ι+1+β)
  refine ⟨M,e,he,h 1 PosDef.one ?_,fun l δ hδ hl hb w hw A S hf hv => h A hf.pos ?_⟩
  · have h₁ : Matrix.trace P = Fintype.card ι := by simp [Matrix.trace,Matrix.diag,hu]
    rw [mul_one,Matrix.det_one,log_one,mul_zero,sub_zero,h₁]
    linarith
  · have hn (i : ι) : 0 ≤ w i := ha.trans (hw.1 i)
    have h₁ := value_lower (w := w) hf hδ hl hP hu hn hw.2
    have h₂ := value_const hu hn hw.2 l δ
    rw [hb] at h₁
    linarith only [h₁,h₂,hv]

/-- The joint minimum over weights, precision and path is attained. -/
theorem best_exists (hP : P.PosDef) (hu : ∀ i, P i i = 1) (hδ : 0 < δ) (hl : 0 < l) (ha : 0 ≤ a)
    (hne : (simplex ι a).Nonempty) (z : ι → ℝ) :
    ∃ w A S, Best (simplex ι a) l δ P z w A S := by
  obtain ⟨M,e,he,h₁,hc⟩ := sublevel_capsule hP hu (β := δ*l) (by positivity) ha
  let D : Set ((ι → ℝ) × Matrix ι ι ℝ × (ℕ → Matrix ι ι ℝ)) :=
    simplex ι a ×ˢ Quad.capsule ι M e ×ˢ paths P l
  have hD : IsCompact D := (simplex_compact ha).prod ((capsule_compact M e).prod (paths_compact hu l))
  have hF {A : Matrix ι ι ℝ} {S : ℕ → Matrix ι ι ℝ} (hA : A ∈ Quad.capsule ι M e) (hS : S ∈ paths P l) :
      Feas P l A S := ⟨capsule_pos he hA,hS.1,hS.2.1,hS.2.2 l le_rfl⟩
  have hk : (fun _ => Kmat P) ∈ paths P l :=
    ⟨(Feas.const hP hu l).zero,fun _ _ => le_rfl,fun _ _ => rfl⟩
  obtain ⟨w₀,hw₀⟩ := hne
  obtain ⟨⟨w,A,S⟩,⟨hw,hA,hS⟩,hm⟩ := hD.exists_isMinOn (f := fun x =>
      value l δ P x.1 x.2.1 x.2.2-2*∑ i, x.1 i*z i) ⟨(w₀,1,fun _ => Kmat P),hw₀,h₁,hk⟩ (by
    rintro ⟨w,A,S⟩ ⟨hw,hA,hS⟩
    apply ContinuousAt.continuousWithinAt
    have t₁ : Tendsto (fun x : (ι → ℝ) × Matrix ι ι ℝ × (ℕ → Matrix ι ι ℝ) => x.1)
      (𝓝 (w,A,S)) (𝓝 w) := continuous_fst.tendsto _
    have t₂ : Tendsto (fun x : (ι → ℝ) × Matrix ι ι ℝ × (ℕ → Matrix ι ι ℝ) => x.2.1)
      (𝓝 (w,A,S)) (𝓝 A) := (continuous_fst.comp continuous_snd).tendsto _
    have t₃ (k : ℕ) : Tendsto (fun x : (ι → ℝ) × Matrix ι ι ℝ × (ℕ → Matrix ι ι ℝ) => x.2.2 k)
      (𝓝 (w,A,S)) (𝓝 (S k)) :=
      ((continuous_apply k).comp (continuous_snd.comp continuous_snd)).tendsto _
    exact (value_limit t₁ t₂ t₃ hl fun k hk =>
      ((hF hA hS).prec_pos hδ.le w hk.le).det_pos.ne').sub
        ((tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp t₁ i).mul_const (z i)).const_mul 2))
  have hm (w' : ι → ℝ) (hw' : w' ∈ simplex ι a) (A' : Matrix ι ι ℝ) (hA' : A' ∈ capsule ι M e)
      (S' : ℕ → Matrix ι ι ℝ) (hS' : S' ∈ paths P l) :
      value l δ P w A S-2*∑ i, w i*z i ≤ value l δ P w' A' S'-2*∑ i, w' i*z i :=
    isMinOn_iff.mp hm (w',A',S') ⟨hw',hA',hS'⟩
  clear_value D
  refine ⟨w,A,S,hw,hF hA hS,fun w' hw' A' S' hf => ?_⟩
  by_cases hv : value l δ P w' A' S' ≤ value l δ P w' 1 (fun _ => Kmat P)
  · let T : ℕ → Matrix ι ι ℝ := fun k => if k ≤ l then S' k else Kmat P
    have hT : ∀ k ≤ l, S' k = T k := fun k hk => (if_pos hk).symm
    have hT' : T ∈ paths P l := by
      refine ⟨?_,fun k hk => ?_,fun k hk => ?_⟩
      · rw [←hT 0 (Nat.zero_le l)]; exact hf.zero
      · rw [←hT k hk.le,←hT (k+1) hk]; exact hf.mono k hk
      · rcases hk.eq_or_lt with e|e
        · rw [←e,←hT l le_rfl]; exact hf.last
        · exact if_neg (not_le.mpr e)
    rw [value_congr hT]
    exact hm w' hw' A' (hc l δ hδ hl rfl w' hw' A' S' hf hv) T hT'
  · exact (hm w' hw' 1 h₁ _ hk).trans (sub_le_sub_right (le_of_not_ge hv) _)

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.best_exists
