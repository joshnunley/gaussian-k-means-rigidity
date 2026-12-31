import JointDualPath
open Real Finset Matrix Filter Topology
open scoped MatrixOrder
noncomputable section
namespace Lloyd.Joint.Trial.Quad

theorem slope_nn {f : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt f D 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), f 0 ≤ f s) : 0 ≤ D := by
  have ht := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  refine ge_of_tendsto ht ?_
  filter_upwards [h,self_mem_nhdsWithin] with s hs hp
  rw [zero_add,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hp)) (sub_nonneg.mpr hs)

/-- Second order test at the end of an interval. -/
theorem curve_nn {f f' : ℝ → ℝ} {D : ℝ} (hf : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt f (f' s) s)
    (hz : f' 0 = 0) (hd : HasDerivAt f' D 0) (h : ∀ᶠ s in 𝓝[>] (0:ℝ), f 0 ≤ f s) : 0 ≤ D := by
  by_contra! hn
  have ht := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have h₁ := ht.eventually (gt_mem_nhds hn)
  have h₂ : ∀ᶠ s in 𝓝[>] (0:ℝ), f' s < 0 := by
    filter_upwards [h₁,self_mem_nhdsWithin] with s hs hp
    rw [zero_add,smul_eq_mul,hz,sub_zero] at hs
    exact (mul_neg_iff.mp hs).resolve_right (fun h => (h.1.trans (inv_pos.mpr hp)).false) |>.2
  obtain ⟨a,ha,hA⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h₂.and (hf.filter_mono nhdsWithin_le_nhds))
  have h₃ := (h.and (Ioo_mem_nhdsGT ha))
  obtain ⟨s,hs,hm⟩ := h₃.exists
  have hc (x : ℝ) (hx : x ∈ Set.Icc 0 s) : HasDerivAt f (f' x) x := by
    rcases hx.1.eq_or_lt with e|e
    · rw [←e]; exact hf.self_of_nhds
    · exact (hA ⟨e,hx.2.trans_lt hm.2⟩).2
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f f' hm.1
    (fun x hx => (hc x hx).continuousAt.continuousWithinAt)
    (fun x hx => hc x (Set.Ioo_subset_Icc_self hx))
  have hv := (hA ⟨hx.1,hx.2.trans hm.2⟩).1
  rw [he] at hv
  have := div_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hm.1.le)
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {δ t : ℝ} {w z : ι → ℝ}
  {A P Q R T : Matrix ι ι ℝ} {S : ℕ → Matrix ι ι ℝ} {W : Set (ι → ℝ)}

/-- A joint minimizer over the weights, the initial precision and the path. -/
structure Best (W : Set (ι → ℝ)) (l : ℕ) (δ : ℝ) (P : Matrix ι ι ℝ) (z w : ι → ℝ)
    (A : Matrix ι ι ℝ) (S : ℕ → Matrix ι ι ℝ) : Prop where
  mem : w ∈ W
  feas : Feas P l A S
  least : ∀ w' ∈ W, ∀ A' S', Feas P l A' S' →
    value l δ P w A S-2*∑ i, w i*z i ≤ value l δ P w' A' S'-2*∑ i, w' i*z i

theorem Best.path (h : Best W l δ P z w A S) {A' : Matrix ι ι ℝ} {S' : ℕ → Matrix ι ι ℝ}
    (hf : Feas P l A' S') : value l δ P w A S ≤ value l δ P w A' S' := by
  linarith only [h.least w h.mem A' S' hf]

omit [Fintype ι] [DecidableEq ι] in
theorem matDeriv_const (A : Matrix ι ι ℝ) (t : ℝ) : matDeriv (fun _ => A) 0 t :=
  fun i j => hasDerivAt_const t (A i j)

omit [Fintype ι] [DecidableEq ι] in
theorem curD_zero (w : ι → ℝ) (S S' : Matrix ι ι ℝ) : curD w 0 S S' = wt w S' := by
  ext i j; simp [curD,wt]

omit [DecidableEq ι] in
theorem psumD_zero (w : ι → ℝ) (S S' : Matrix ι ι ℝ) :
    psumD w 0 S S' = ∑ i, ∑ j, w i*w j*(back (S i j)*S' i j) := by simp [psumD]

omit [Fintype ι] [DecidableEq ι] in
theorem herm_smul (h : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := h.smul (star_trivial c)

omit [Fintype ι] [DecidableEq ι] in
theorem tail_herm {B : ℕ → Matrix ι ι ℝ} (h : ∀ k < l, (B k).IsHermitian) {j : ℕ} (hj : j < l) :
    (tail l B j).IsHermitian := by
  refine (herm_smul (h j hj) _).sub ?_
  ext a b
  simp only [conjTranspose_apply,star_trivial,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun k hk => by rw [matSym (h k (mem_Ico.mp hk).2) b a]

theorem Feas.reach_herm (h : Feas P l A S) (hδ : 0 < δ) (hP : P.IsHermitian) (w : ι → ℝ)
    {j : ℕ} (hj : j < l) : (reach l δ P A (cur w S) j).IsHermitian :=
  hP.sub (herm_smul (tail_herm (fun _ hk => (h.prec_pos hδ.le w hk.le).inv.isHermitian) hj) _)

theorem Feas.cur_nn (h : Feas P l A S) (w : ι → ℝ) {k : ℕ} (hk : k ≤ l) : 0 ≤ cur w S k :=
  wt_nn w (h.nn hk)

/-- Stationarity in the initial precision. -/
theorem Best.initial (h : Best W l δ P z w A S) (hδ : 0 < δ) (hl : 0 < l) (hP : P.IsHermitian) :
    reach l δ P A (cur w S) 0 = A⁻¹*cur w S 0*A⁻¹ := by
  let N := reach l δ P A (cur w S) 0-A⁻¹*cur w S 0*A⁻¹
  have hN : N.IsHermitian := (h.feas.reach_herm hδ hP w hl).sub
    (sandwich (nonneg_psd.mp (h.feas.cur_nn w (Nat.zero_le l))) h.feas.pos.inv.isHermitian).isHermitian
  have hd := value_deriv (δ := δ) (l := l) (t := 0) (w := fun _ => w) (A := fun s => A+s • N)
    (S := fun _ => S) (w' := 0) (S' := fun _ => 0) (fun i => hasDerivAt_const _ _)
    (matDeriv.line A N 0) (fun k => matDeriv_const (S k) 0)
    (fun k hk => by rw [zero_smul,add_zero]; exact (h.feas.prec_pos hδ.le w hk.le).det_pos.ne') hl hδ.ne' P
  have hz (T : Matrix ι ι ℝ) : curD w 0 T 0 = 0 := by rw [curD_zero,wt_zero]
  have hz' (T : Matrix ι ι ℝ) : psumD w 0 T 0 = 0 := by simp [psumD]
  simp only [zero_smul,add_zero,hz,hz',mul_zero,trace_zero,sub_zero,sum_const_zero] at hd
  have hm : IsLocalMin (fun s : ℝ => value l δ P w (A+s • N) S) 0 := by
    filter_upwards [pos_near h.feas.pos hN] with s hs
    rw [zero_smul,add_zero]
    exact h.path ⟨hs,h.feas.zero,h.feas.mono,h.feas.last⟩
  have he := hm.hasDerivAt_eq_zero hd
  have hs : Matrix.trace (Nᴴ*N) = 0 := by rw [hN.eq]; exact he
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hs)

theorem Feas.reach_step (_h : Feas P l A S) (w : ι → ℝ) {j : ℕ} (hj : j+1 < l) :
    reach l δ P A (cur w S) (j+1)-reach l δ P A (cur w S) j =
      (δ*(j+1))⁻¹ • ((prec δ A (cur w S) j)⁻¹-(prec δ A (cur w S) (j+1))⁻¹) := by
  rw [reach,reach,sub_sub_sub_cancel_left,←smul_sub,tail_step _ hj,smul_smul,mul_inv,one_div]

theorem Feas.reach_mono (h : Feas P l A S) (hδ : 0 < δ) (w : ι → ℝ) {j : ℕ} (hj : j+1 < l) :
    reach l δ P A (cur w S) j ≤ reach l δ P A (cur w S) (j+1) := by
  rw [←sub_nonneg,h.reach_step w hj]
  exact smul_nonneg (by positivity) (sub_nonneg.mpr
    (inv_anti (h.prec_pos hδ.le w (by omega)) (h.step hδ.le w (by omega))))

theorem Feas.reach_mono' (h : Feas P l A S) (hδ : 0 < δ) (w : ι → ℝ) {j k : ℕ} (hj : j ≤ k)
    (hk : k < l) : reach l δ P A (cur w S) j ≤ reach l δ P A (cur w S) k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.reach_mono hδ w hk)

theorem Feas.reach_last (_h : Feas P l A S) (hl : 0 < l) (w : ι → ℝ) :
    P-reach l δ P A (cur w S) (l-1) = (δ*l)⁻¹ • (prec δ A (cur w S) (l-1))⁻¹ := by
  rw [reach,sub_sub_cancel,tail_last _ hl,smul_smul,mul_inv,one_div]

theorem Feas.reach_le (h : Feas P l A S) (hδ : 0 < δ) (w : ι → ℝ) {j : ℕ} (hj : j < l) :
    reach l δ P A (cur w S) j ≤ P := by
  have hl : 0 < l := by omega
  refine (h.reach_mono' hδ w (show j ≤ l-1 by omega) (by omega)).trans ?_
  rw [←sub_nonneg,h.reach_last hl w]
  exact smul_nonneg (by positivity) (nonneg_psd.mpr (h.prec_pos hδ.le w (by omega)).inv.posSemidef)

/-- The path of sign correlations read from the inverse precisions is a competitor. -/
theorem Feas.reach_feas (h : Feas P l A S) (hδ : 0 < δ) (hu : ∀ i, P i i = 1) (w : ι → ℝ)
    (h₀ : 0 ≤ reach l δ P A (cur w S) 0) :
    Feas P l A (fun j => if j < l then Kmat (reach l δ P A (cur w S) j) else Kmat P) := by
  have hn (j : ℕ) (hj : j < l) : 0 ≤ reach l δ P A (cur w S) j := by
    induction j with
    | zero => exact h₀
    | succ j ih => exact (ih (by omega)).trans (h.reach_mono hδ w hj)
  have hd (j : ℕ) (hj : j < l) (i : ι) : reach l δ P A (cur w S) j i i ≤ 1 := by
    have := (matPSD (nonneg_psd.mp (sub_nonneg.mpr (h.reach_le hδ w hj)))).diagonal i
    rw [Matrix.sub_apply,hu] at this
    linarith
  refine ⟨h.pos,?_,fun k hk => ?_,by simp⟩
  · by_cases hl : 0 < l
    · simp only [hl,if_true]; exact Kmat_nn h₀ (hd 0 hl)
    · obtain rfl : l = 0 := by omega
      simpa [h.last] using h.zero
  rw [if_pos hk]
  split
  next hk' => exact Kmat_mono (hn k hk) (h.reach_mono hδ w hk') (hd _ hk')
  next => exact Kmat_mono (hn k hk) (h.reach_le hδ w hk) (fun i => (hu i).le)

theorem Feas.mix {S' : ℕ → Matrix ι ι ℝ} (h : Feas P l A S) (h' : Feas P l A S') {s : ℝ}
    (h₀ : 0 ≤ s) (h₁ : s ≤ 1) : Feas P l A (fun k => S k+s • (S' k-S k)) := by
  have he (X Y : Matrix ι ι ℝ) : X+s • (Y-X) = (1-s) • X+s • Y := by
    rw [smul_sub,sub_smul,one_smul]; abel
  have hs := sub_nonneg.mpr h₁
  refine ⟨h.pos,?_,fun k hk => ?_,?_⟩
  · rw [he]; exact add_nonneg (smul_nonneg hs h.zero) (smul_nonneg h₀ h'.zero)
  · rw [he,he]
    exact add_le_add (smul_le_smul_of_nonneg_left (h.mono k hk) hs)
      (smul_le_smul_of_nonneg_left (h'.mono k hk) h₀)
  · rw [h.last,h'.last,sub_self,smul_zero,add_zero]

theorem Best.reach_nn (h : Best W l δ P z w A S) (hδ : 0 < δ) (hP : P.IsHermitian)
    {k : ℕ} (hk : k < l) : 0 ≤ reach l δ P A (cur w S) k := by
  induction k with
  | zero =>
    rw [h.initial hδ hk hP]
    exact nonneg_psd.mpr (sandwich (nonneg_psd.mp (h.feas.cur_nn w (Nat.zero_le l)))
      h.feas.pos.inv.isHermitian)
  | succ k ih => exact (ih (by omega)).trans (h.feas.reach_mono hδ w hk)

theorem Best.reach_diag (h : Best W l δ P z w A S) (hδ : 0 < δ) (hu : ∀ i, P i i = 1)
    {k : ℕ} (hk : k < l) (i : ι) : reach l δ P A (cur w S) k i i ≤ 1 := by
  have := (matPSD (nonneg_psd.mp (sub_nonneg.mpr (h.feas.reach_le hδ w hk)))).diagonal i
  rw [Matrix.sub_apply,hu] at this
  linarith

theorem Best.reach_bound (h : Best W l δ P z w A S) (hδ : 0 < δ) (hP : P.IsHermitian)
    (hu : ∀ i, P i i = 1) {k : ℕ} (hk : k < l) (a b : ι) :
    |reach l δ P A (cur w S) k a b| ≤ 1 := by
  have hq := nonneg_psd.mp (h.reach_nn hδ hP hk)
  exact (matPSD hq).entry_le (matSym hq.isHermitian) (h.reach_diag hδ hu hk) a b

/-- Stationarity along the path. The path is recovered from the inverse
precisions by the scalar kernel. -/
theorem Best.path_eq (h : Best W l δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 < w i) {j : ℕ} (hj : j < l) :
    S j = Kmat (reach l δ P A (cur w S) j) := by
  have hl : 0 < l := by omega
  let Q := reach l δ P A (cur w S)
  let S₁ : ℕ → Matrix ι ι ℝ := fun j => if j < l then Kmat (Q j) else Kmat P
  have h₀ : 0 ≤ Q 0 := h.reach_nn hδ hP.isHermitian hl
  have hf : Feas P l A S₁ := h.feas.reach_feas hδ hu w h₀
  have hd := value_deriv (δ := δ) (l := l) (t := 0) (w := fun _ => w) (A := fun _ => A)
    (S := fun s k => S k+s • (S₁ k-S k)) (w' := 0) (S' := fun k => S₁ k-S k)
    (fun i => hasDerivAt_const _ _) (matDeriv_const A 0) (fun k => matDeriv.line _ _ 0)
    (fun k hk => by simp only [zero_smul,add_zero]; exact (h.feas.prec_pos hδ.le w hk.le).det_pos.ne')
    hl hδ.ne' P
  simp only [zero_smul,add_zero,mul_zero,trace_zero,zero_add] at hd
  have hlast : S₁ l-S l = 0 := by rw [hf.last,h.feas.last,sub_self]
  have hz' (T : Matrix ι ι ℝ) : psumD w 0 T 0 = 0 := by simp [psumD]
  rw [hlast,curD_zero,wt_zero,hz',mul_zero,trace_zero,sub_zero,mul_zero,zero_sub] at hd
  have hn := slope_nn hd (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    simp only [zero_smul,add_zero]
    exact h.path (h.feas.mix hf hs.1.le hs.2.le))
  have hr (k : ℕ) (hk : k < l) (a b : ι) : |Q k a b| ≤ 1 :=
    h.reach_bound hδ hP.isHermitian hu hk a b
  let g := fun (k : ℕ) (a b : ι) => w a*w b*((Q k a b-back (S k a b))*(K (Q k a b)-K (back (S k a b))))
  have hg (k : ℕ) (hk : k < l) (a b : ι) : 0 ≤ g k a b :=
    mul_nonneg (mul_pos (hw a) (hw b)).le (K_strict (back_bound _) (hr k hk a b)).1
  have he (k : ℕ) (hk : k ∈ range l) :
      Matrix.trace (reach l δ P A (cur w S) k*curD w 0 (S k) (S₁ k-S k))-psumD w 0 (S k) (S₁ k-S k) =
        ∑ a, ∑ b, g k a b := by
    have hk := mem_range.mp hk
    have hS : (S₁ k-S k).IsHermitian :=
      (nonneg_psd.mp (hf.nn hk.le)).isHermitian.sub (nonneg_psd.mp (h.feas.nn hk.le)).isHermitian
    rw [curD_zero,psumD_zero,←pair_trace _ (wt_herm w hS)]
    simp only [Trial.pairing,wt,Matrix.of_apply,←sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [g,S₁,if_pos hk,Matrix.sub_apply,Kmat,Matrix.of_apply,
      K_back (h.feas.bound hu hk.le a b),Q]
    ring
  rw [sum_congr rfl he] at hn
  have hs : ∑ k ∈ range l, ∑ a, ∑ b, g k a b = 0 := by
    apply le_antisymm
    · have := nonpos_of_neg_nonneg hn
      exact nonpos_of_mul_nonpos_right this hδ
    · exact sum_nonneg fun k hk => sum_nonneg fun a _ => sum_nonneg fun b _ => hg k (mem_range.mp hk) a b
  have h₁ := (sum_eq_zero_iff_of_nonneg (fun k hk => sum_nonneg fun a _ => sum_nonneg fun b _ =>
    hg k (mem_range.mp hk) a b)).mp hs j (mem_range.mpr hj)
  ext a b
  have h₂ := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg fun b _ => hg j hj a b)).mp h₁ a (mem_univ a)
  have h₃ := (sum_eq_zero_iff_of_nonneg (fun b _ => hg j hj a b)).mp h₂ b (mem_univ b)
  have h₄ := (mul_eq_zero.mp h₃).resolve_left (mul_pos (hw a) (hw b)).ne'
  have h₅ := (K_strict (back_bound _) (hr j hj a b)).2 h₄
  change S j a b = K (Q j a b)
  rw [←h₅,K_back (h.feas.bound hu hj.le a b)]

theorem Best.back_reach (h : Best W l δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 < w i) {j : ℕ} (hj : j < l) (a b : ι) :
    back (S j a b) = reach l δ P A (cur w S) j a b := by
  rw [show S j a b = K (reach l δ P A (cur w S) j a b) from
    congrFun (congrFun (h.path_eq hδ hP hu hw hj) a) b,back_K (h.reach_bound hδ hP.isHermitian hu hj a b)]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Best.path_eq
