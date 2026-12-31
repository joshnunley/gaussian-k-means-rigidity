import JointDualFirst
open Real Finset Matrix Filter Topology
open scoped MatrixOrder
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {δ t : ℝ} {w z : ι → ℝ}
  {A P Q R T V : Matrix ι ι ℝ} {S : ℕ → Matrix ι ι ℝ} {W : Set (ι → ℝ)}

/-- A change of one layer. -/
def bend (k : ℕ) (V : Matrix ι ι ℝ) (j : ℕ) : Matrix ι ι ℝ := if j = k then V else 0

omit [Fintype ι] [DecidableEq ι] in
theorem bend_self (k : ℕ) (V : Matrix ι ι ℝ) : bend k V k = V := if_pos rfl
omit [Fintype ι] [DecidableEq ι] in
theorem bend_ne {k j : ℕ} (h : j ≠ k) (V : Matrix ι ι ℝ) : bend k V j = 0 := if_neg h

omit [Fintype ι] [DecidableEq ι] in
theorem cur_bend (w : ι → ℝ) (k : ℕ) (V : Matrix ι ι ℝ) : cur w (bend k V) = bend k (wt w V) := by
  funext j
  unfold cur bend
  split
  · rfl
  · exact wt_zero w

omit [Fintype ι] [DecidableEq ι] in
theorem prec_bend (δ : ℝ) (Z : Matrix ι ι ℝ) (k : ℕ) :
    prec δ 0 (bend k Z) k = (δ*k) • Z := by
  rw [prec,bend_self,sum_eq_zero (fun j hj => bend_ne (mem_range.mp hj).ne Z),sub_zero,zero_add,smul_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem prec_bend_later (δ : ℝ) (Z : Matrix ι ι ℝ) {k j : ℕ} (h : k < j) :
    prec δ 0 (bend k Z) j = -(δ • Z) := by
  rw [prec,bend_ne h.ne',smul_zero,zero_sub,zero_add,smul_neg]
  simp only [bend]
  rw [sum_ite_eq',if_pos (mem_range.mpr h)]

omit [Fintype ι] [DecidableEq ι] in
theorem cur_line (w : ι → ℝ) (S V : ℕ → Matrix ι ι ℝ) (s : ℝ) (j : ℕ) :
    cur w (fun j => S j+s • V j) j = cur w S j+s • cur w V j := by
  ext a b; simp only [cur,wt,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem prec_line (δ : ℝ) (A : Matrix ι ι ℝ) (U V : ℕ → Matrix ι ι ℝ) (s : ℝ) (j : ℕ) :
    prec δ A (fun j => U j+s • V j) j = prec δ A U j+s • prec δ 0 V j := by
  simp only [prec,sum_add_distrib,←smul_sum]
  ext a b
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.zero_apply,smul_eq_mul]
  ring

theorem Best.second (h : Best W l δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 < w i) {k : ℕ} (hk : k < l) (hV : V.IsHermitian)
    (hf : ∀ᶠ s in 𝓝[>] (0:ℝ), Feas P l A (fun j => S j+s • bend k V j)) :
    (k:ℝ)/(k+1)*quadratic (prec δ A (cur w S) k)⁻¹ (wt w V) +
      ∑ j ∈ Ico (k+1) l, coef j*quadratic (prec δ A (cur w S) j)⁻¹ (wt w V) ≤
        dual w (reach l δ P A (cur w S) k) (wt w V) := by
  have hl : 0 < l := by omega
  let Z := wt w V
  have hZ : Z.IsHermitian := wt_herm w hV
  let D := fun j => prec δ A (cur w S) j
  let E := fun j => prec δ 0 (bend k Z) j
  have hD (j : ℕ) (hj : j ≤ l) : (D j).PosDef := h.feas.prec_pos hδ.le w hj
  have hE (j : ℕ) : (E j).IsHermitian := by
    unfold E
    rcases lt_trichotomy j k with e|e|e
    · rw [prec,bend_ne e.ne,sum_eq_zero (fun i hi => bend_ne ((mem_range.mp hi).trans e).ne Z)]
      simp
    · rw [e,prec_bend]; exact herm_smul hZ _
    · rw [prec_bend_later δ Z e]; exact (herm_smul hZ _).neg
  have he (s : ℝ) (j : ℕ) : prec δ A (cur w (fun j => S j+s • bend k V j)) j = D j+s • E j := by
    have : cur w (fun j => S j+s • bend k V j) = fun j => cur w S j+s • bend k Z j := by
      funext j; rw [cur_line,cur_bend]
    rw [this,prec_line]
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), ∀ j ∈ range l, (D j+s • E j).PosDef :=
    (eventually_all_finset _).mpr fun j hj => pos_near (hD j (mem_range.mp hj).le) (hE j)
  let g := fun s : ℝ => -δ*(Matrix.trace (reach l δ P A (cur w (fun j => S j+s • bend k V j)) k*Z)-
    ∑ a, ∑ b, w a*w b*(back (S k a b+s*V a b)*V a b))
  have h₁ : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt
      (fun s => value l δ P w A (fun j => S j+s • bend k V j)) (g s) s := by
    filter_upwards [hnear] with s hs
    have hd := value_deriv (δ := δ) (l := l) (t := s) (w := fun _ => w) (A := fun _ => A)
      (S := fun s j => S j+s • bend k V j) (w' := 0) (S' := bend k V)
      (fun i => hasDerivAt_const _ _) (matDeriv_const A s) (fun j => matDeriv.line _ _ s)
      (fun j hj => by rw [he]; exact (hs j (mem_range.mpr hj)).det_pos.ne') hl hδ.ne' P
    refine hd.congr_deriv ?_
    rw [mul_zero,trace_zero,zero_add,bend_ne hk.ne',curD_zero,wt_zero,mul_zero,trace_zero]
    have hz (T : Matrix ι ι ℝ) : psumD w 0 T 0 = 0 := by simp [psumD]
    rw [hz,sub_zero,mul_zero,zero_sub,sum_eq_single k]
    · rw [bend_self,curD_zero,psumD_zero,←neg_mul]
      simp only [g,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      rfl
    · intro j _ hj
      rw [bend_ne hj,curD_zero,wt_zero,hz,mul_zero,trace_zero,sub_zero]
    · exact fun hn => (hn (mem_range.mpr hk)).elim
  have h₂ : g 0 = 0 := by
    have e : (fun j => S j+(0:ℝ) • bend k V j) = S := by funext j; simp
    simp only [g,e,zero_mul,add_zero]
    rw [←pair_trace _ hZ,mul_eq_zero]
    right
    rw [sub_eq_zero]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [h.back_reach hδ hP hu hw hk]
    simp only [Z,wt,Matrix.of_apply]
    ring
  have hB (j : ℕ) (hj : j < l) : matDeriv (fun s : ℝ => (D j+s • E j)⁻¹)
      (-((D j)⁻¹*E j*(D j)⁻¹)) 0 := by
    have := (matDeriv.line (D j) (E j) 0).inv (by simpa using (hD j hj.le).det_pos.ne')
    simpa using this
  have h₃ : HasDerivAt g (-δ*((k:ℝ)/(k+1)*quadratic (D k)⁻¹ Z +
      ∑ j ∈ Ico (k+1) l, coef j*quadratic (D j)⁻¹ Z -
        ∑ a, ∑ b, w a*w b*(π/2*cos (π/2*S k a b)*V a b*V a b))) 0 := by
    have hr : HasDerivAt (fun s : ℝ => Matrix.trace
        (reach l δ P A (cur w (fun j => S j+s • bend k V j)) k*Z))
        ((k:ℝ)/(k+1)*quadratic (D k)⁻¹ Z+∑ j ∈ Ico (k+1) l, coef j*quadratic (D j)⁻¹ Z) 0 := by
      have e (s : ℝ) : Matrix.trace (reach l δ P A (cur w (fun j => S j+s • bend k V j)) k*Z) =
          Matrix.trace (P*Z)-δ⁻¹*(1/((k:ℝ)+1)*Matrix.trace ((D k+s • E k)⁻¹*Z)-
            ∑ j ∈ Ico (k+1) l, coef j*Matrix.trace ((D j+s • E j)⁻¹*Z)) := by
        simp only [reach,tail,he,Matrix.sub_mul,Matrix.smul_mul,Matrix.sum_mul,Matrix.trace_sub,
          Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul]
      have hc (j : ℕ) (hj : j < l) := ((hB j hj).mul_const Z).trace
      have hd := ((((hc k hk).const_mul (1/((k:ℝ)+1))).fun_sub (HasDerivAt.fun_sum (u := Ico (k+1) l) fun j hj =>
        (hc j (mem_Ico.mp hj).2).const_mul (coef j))).const_mul δ⁻¹).const_sub (Matrix.trace (P*Z))
      simp only [e]
      refine hd.congr_deriv ?_
      have hq (j : ℕ) : Matrix.trace ((D j)⁻¹*Z*(D j)⁻¹*Z) = quadratic (D j)⁻¹ Z := by
        rw [quadratic_swap]; rfl
      have h₁ : Matrix.trace (-((D k)⁻¹*E k*(D k)⁻¹)*Z) = -(δ*k*quadratic (D k)⁻¹ Z) := by
        simp only [E,prec_bend,Matrix.mul_smul,Matrix.smul_mul,Matrix.neg_mul,Matrix.trace_neg,
          Matrix.trace_smul,smul_eq_mul,hq]
      have h₂ (j : ℕ) (hj : j ∈ Ico (k+1) l) :
          coef j*Matrix.trace (-((D j)⁻¹*E j*(D j)⁻¹)*Z) = δ*(coef j*quadratic (D j)⁻¹ Z) := by
        have : k < j := (mem_Ico.mp hj).1
        simp only [E,prec_bend_later δ Z this,Matrix.mul_neg,Matrix.mul_smul,Matrix.smul_mul,
          Matrix.neg_mul,neg_neg,Matrix.trace_smul,smul_eq_mul,hq]
        ring
      rw [h₁,sum_congr rfl h₂,←mul_sum]
      field_simp
      ring
    have hs : HasDerivAt (fun s : ℝ => ∑ a, ∑ b, w a*w b*(back (S k a b+s*V a b)*V a b))
        (∑ a, ∑ b, w a*w b*(π/2*cos (π/2*S k a b)*V a b*V a b)) 0 := by
      refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
      have h₁ : HasDerivAt (fun s : ℝ => S k a b+s*V a b) (V a b) 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (V a b)).const_add (S k a b)
      have h₂ := (back_deriv (S k a b+0*V a b)).comp (0:ℝ) h₁
      rw [zero_mul,add_zero] at h₂
      exact (h₂.mul_const (V a b)).const_mul _
    exact (hr.fun_sub hs).const_mul (-δ)
  have h₄ := curve_nn h₁ h₂ h₃ (hf.mono fun s hs => by
    have e : (fun j => S j+(0:ℝ) • bend k V j) = S := by funext j; simp
    rw [e]
    exact h.path hs)
  have h₅ := nonpos_of_mul_nonneg_right h₄ (neg_lt_zero.mpr hδ)
  refine (sub_nonpos.mp h₅).trans_eq ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hr : reach l δ P A (cur w S) k a b = back (S k a b) :=
    (h.back_reach hδ hP hu hw hk a b).symm
  have hk' := (mul_pos (hw a) (hw b)).ne'
  simp only [H,Matrix.of_apply,hr]
  rw [curvature (h.feas.bound hu hk.le a b)]
  simp only [wt,Matrix.of_apply]
  field_simp

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Best.second
