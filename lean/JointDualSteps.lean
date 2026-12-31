import JointDualEdge
import JointDualSecond
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {l k : ℕ} {δ β a M e c η r s K : ℝ} {w z : ι → ℝ}
  {A B B' N P Q R T V X Z D D' : Matrix ι ι ℝ} {S S' : ℕ → Matrix ι ι ℝ} {W : Set (ι → ℝ)}

theorem trace_cap (h : 0 ≤ X) : X ≤ Matrix.trace X • (1 : Matrix ι ι ℝ) := by
  have hx := nonneg_psd.mp h
  rw [←sub_nonneg]
  refine positive_matrix (P := fun i j => (Matrix.trace X • (1 : Matrix ι ι ℝ)-X) i j) ?_ ?_
  · exact matSym ((Matrix.isHermitian_one.smul (star_trivial _)).sub hx.isHermitian)
  intro v
  obtain ⟨u,hu⟩ := factor_euclidean (matSym hx.isHermitian) (matPSD hx)
  have h₁ : bil (fun i j => X i j) v v = ‖∑ i, v i • u i‖^2 := by
    rw [←real_inner_self_eq_norm_sq,sum_inner]
    simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,hu,bil]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h₂ : bil (fun i j => (Matrix.trace X • (1 : Matrix ι ι ℝ)) i j) v v =
      (∑ i, v i^2)*∑ i, ‖u i‖^2 := by
    have : ∑ i, ‖u i‖^2 = Matrix.trace X := sum_congr rfl fun i _ => by
      rw [←real_inner_self_eq_norm_sq,hu]; rfl
    rw [this,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq,
      mem_univ,if_true]
    ring
  have h₃ : ‖∑ i, v i • u i‖^2 ≤ (∑ i, v i^2)*∑ i, ‖u i‖^2 := by
    have ha : ‖∑ i, v i • u i‖ ≤ ∑ i, |v i| * ‖u i‖ :=
      (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => by rw [norm_smul,Real.norm_eq_abs])
    have hb := sum_mul_sq_le_sq_mul_sq univ (fun i => |v i|) (fun i => ‖u i‖)
    simp only [sq_abs] at hb
    exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans hb
  have h₄ : bil (fun i j => (Matrix.trace X • (1 : Matrix ι ι ℝ)-X) i j) v v =
      bil (fun i j => (Matrix.trace X • (1 : Matrix ι ι ℝ)) i j) v v-bil (fun i j => X i j) v v := by
    simp only [bil,Matrix.sub_apply,mul_sub,sum_sub_distrib]
  rw [h₄,h₁,h₂]
  linarith only [h₃]

theorem trace_mul_le (hX : 0 ≤ X) (h : A ≤ c • 1) : Matrix.trace (A*X) ≤ c*Matrix.trace X := by
  have := trace_mono_left hX h
  rwa [Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul] at this

omit [DecidableEq ι] in
theorem trace_nn (hX : 0 ≤ X) : 0 ≤ Matrix.trace X := (nonneg_psd.mp hX).trace_nonneg

omit [DecidableEq ι] in
theorem trace_le (h : A ≤ B) : Matrix.trace A ≤ Matrix.trace B := by
  have := trace_nn (sub_nonneg.mpr h)
  rw [Matrix.trace_sub] at this
  linarith

omit [DecidableEq ι] in
theorem sand_nn (hB : 0 ≤ B) (hZ : 0 ≤ Z) : 0 ≤ Z*B*Z :=
  nonneg_psd.mpr (sandwich (nonneg_psd.mp hB) (nonneg_psd.mp hZ).isHermitian)

/-- Size of the matrix Z B Z. -/
theorem sand_trace (hk : 0 ≤ K) (hK : B ≤ K • 1) (hZ : 0 ≤ Z) (hz : Matrix.trace Z ≤ 1) :
    Matrix.trace (Z*B*Z) ≤ K := by
  have h₁ := trace_le (sandwich_mono hK (nonneg_psd.mp hZ).isHermitian)
  rw [Matrix.mul_smul,mul_one,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at h₁
  have h₂ := trace_mul_le hZ (trace_cap hZ)
  have h₃ := mul_le_one₀ hz (trace_nn hZ) hz
  exact h₁.trans (mul_le_of_le_one_right hk (h₂.trans h₃))

theorem quad_le (hB : 0 ≤ B) (hk : 0 ≤ K) (hK : B ≤ K • 1) (hZ : 0 ≤ Z) (hz : Matrix.trace Z ≤ 1) :
    quadratic B Z ≤ K^2 := by
  rw [quadratic,Matrix.trace_mul_comm,sq]
  exact (trace_mul_le (sand_nn hB hZ) hK).trans (mul_le_mul_of_nonneg_left (sand_trace hk hK hZ hz) hk)

theorem quad_gap (hB : 0 ≤ B') (h : B' ≤ B) (hr : 0 ≤ r) (ht : B-B' ≤ r • P) (hP : 0 ≤ P)
    (hk : 0 ≤ K) (hK : B ≤ K • 1) (hZ : 0 ≤ Z) (hz : Matrix.trace Z ≤ 1) :
    quadratic B Z ≤ quadratic B' Z+2*r*(Matrix.trace P*K) := by
  have hh := (nonneg_psd.mp hZ).isHermitian
  have e₁ : Matrix.trace (Z*(B-B')*Z*B') = Matrix.trace (Z*B'*Z*(B-B')) := by
    rw [Matrix.mul_assoc (Z*(B-B')),Matrix.trace_mul_comm,←Matrix.mul_assoc]
  have e₂ : quadratic B Z = quadratic B' Z+Matrix.trace (Z*B*Z*(B-B'))+
      Matrix.trace (Z*B'*Z*(B-B')) := by
    rw [←e₁]
    simp only [quadratic,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]
    ring
  have h₀ := hB.trans h
  have hp (M : Matrix ι ι ℝ) (hM : 0 ≤ M) (hm : M ≤ B) :
      Matrix.trace (Z*M*Z*(B-B')) ≤ r*(Matrix.trace P*K) := by
    refine (trace_mono (sand_nn hM hZ) ht).trans ?_
    rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hr
    refine (trace_mono_left hP (sandwich_mono hm hh)).trans ?_
    rw [Matrix.trace_mul_comm]
    exact (trace_mul_le (sand_nn h₀ hZ) (trace_cap hP)).trans
      (mul_le_mul_of_nonneg_left (sand_trace hk hK hZ hz) (trace_nn hP))
  linarith only [e₂,hp B h₀ le_rfl,hp B' hB h]

omit [Fintype ι] [DecidableEq ι] in
theorem inv_step (x : ℕ) : 0 < (x:ℝ)+1 := by positivity

/-- Decrease of the inverse precision over several layers. -/
theorem Feas.inv_drop (h : Feas P l A S) (hδ : 0 < δ) (w : ι → ℝ)
    (h₀ : 0 ≤ reach l δ P A (cur w S) 0) {j : ℕ} (hk : k ≤ j) (hj : j < l) :
    (prec δ A (cur w S) k)⁻¹-(prec δ A (cur w S) j)⁻¹ ≤ (δ*j) • P := by
  have hr : ∀ j, k ≤ j → j < l → (prec δ A (cur w S) k)⁻¹-(prec δ A (cur w S) j)⁻¹ ≤
      (δ*j) • (reach l δ P A (cur w S) j-reach l δ P A (cur w S) k) := by
    intro j hk
    induction j, hk using Nat.le_induction with
    | base => intro _; simp
    | succ j hk ih =>
      intro hj
      have h₁ := ih (by omega)
      have h₂ : (prec δ A (cur w S) j)⁻¹-(prec δ A (cur w S) (j+1))⁻¹ =
          (δ*((j+1:ℕ):ℝ)) • (reach l δ P A (cur w S) (j+1)-reach l δ P A (cur w S) j) := by
        rw [h.reach_step w hj,smul_smul,Nat.cast_add,Nat.cast_one,mul_inv_cancel₀ (by positivity),one_smul]
      have hm : reach l δ P A (cur w S) k ≤ reach l δ P A (cur w S) j := by
        clear ih h₁ h₂
        induction j, hk using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ ih => exact (ih (by omega)).trans (h.reach_mono hδ w (by omega))
      have h₃ : (δ*j) • (reach l δ P A (cur w S) j-reach l δ P A (cur w S) k) ≤
          (δ*((j+1:ℕ):ℝ)) • (reach l δ P A (cur w S) j-reach l δ P A (cur w S) k) :=
        smul_le_smul_of_nonneg_right (by push_cast; nlinarith) (sub_nonneg.mpr hm)
      calc _ = ((prec δ A (cur w S) k)⁻¹-(prec δ A (cur w S) j)⁻¹)+
            ((prec δ A (cur w S) j)⁻¹-(prec δ A (cur w S) (j+1))⁻¹) := by abel
        _ ≤ _ := add_le_add (h₁.trans h₃) h₂.le
        _ = _ := by rw [←smul_add]; congr 1; abel
  refine (hr j hk hj).trans (smul_le_smul_of_nonneg_left ?_ (by positivity))
  have hn : 0 ≤ reach l δ P A (cur w S) k := by
    have : k < l := by omega
    clear hr hk
    induction k with
    | zero => exact h₀
    | succ k ih => exact (ih (by omega)).trans (h.reach_mono hδ w this)
  exact (sub_le_self _ hn).trans (h.reach_le hδ w hj)

/-- Weighted average of the quadratic forms after a layer. -/
def avg (l k : ℕ) (B : ℕ → Matrix ι ι ℝ) (Z : Matrix ι ι ℝ) : ℝ :=
  (k:ℝ)/(k+1)*quadratic (B k) Z+∑ j ∈ Ico (k+1) l, coef j*quadratic (B j) Z

theorem coef_block {J : ℕ} (hk : k+1 ≤ J) : ∑ j ∈ Ico (k+1) J, coef j = 1/((k:ℝ)+1)-1/J := by
  induction J, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn,ih,coef_split (by omega)]
    push_cast; ring

omit [DecidableEq ι] in
theorem average {B : ℕ → Matrix ι ι ℝ} {J : ℕ} {C E : ℝ} (hJ : 0 < J) (hl : J < l)
    (hq : 0 ≤ quadratic (B k) Z) (hC : quadratic (B k) Z ≤ C) (hE : 0 ≤ E)
    (hn : ∀ j, k ≤ j → j < l → 0 ≤ quadratic (B j) Z)
    (h : ∀ j, k ≤ j → j < J → quadratic (B k) Z ≤ quadratic (B j) Z+E) :
    quadratic (B k) Z ≤ avg l k B Z+C/J+E := by
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have e : quadratic (B k) Z = (k:ℝ)/(k+1)*quadratic (B k) Z+1/((k:ℝ)+1)*quadratic (B k) Z := by
    field_simp
  unfold avg
  rcases le_or_gt J k with hc|hc
  · have h₁ : 1/((k:ℝ)+1)*quadratic (B k) Z ≤ C/J := by
      rw [div_eq_inv_mul C,one_div]
      refine mul_le_mul (inv_anti₀ hJ' ?_) hC hq (by positivity)
      have : (J:ℝ) ≤ k := Nat.cast_le.mpr hc
      linarith
    have h₂ : 0 ≤ ∑ j ∈ Ico (k+1) l, coef j*quadratic (B j) Z := sum_nonneg fun j hj =>
      mul_nonneg (coef_nn j) (hn j (by have := (mem_Ico.mp hj).1; omega) (mem_Ico.mp hj).2)
    linarith only [e,h₁,h₂,hE]
  · have h₁ : ∑ j ∈ Ico (k+1) J, coef j*(quadratic (B k) Z-E) ≤
        ∑ j ∈ Ico (k+1) l, coef j*quadratic (B j) Z := by
      refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
        (h j (by have := (mem_Ico.mp hj).1; omega) (mem_Ico.mp hj).2)) (coef_nn j)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hl.le) fun j hj _ =>
        mul_nonneg (coef_nn j) (hn j (by have := (mem_Ico.mp hj).1; omega) (mem_Ico.mp hj).2)
    rw [←sum_mul,coef_block (by omega)] at h₁
    have h₂ : 1/((k:ℝ)+1) ≤ 1 := by
      rw [div_le_one (inv_step k)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h₃ : 1/(J:ℝ)*quadratic (B k) Z ≤ C/J := by
      rw [div_eq_inv_mul C,one_div]; exact mul_le_mul_of_nonneg_left hC (by positivity)
    have h₄ : (1/((k:ℝ)+1)-1/J)*E ≤ E :=
      mul_le_of_le_one_left hE (by have : 0 < 1/(J:ℝ) := by positivity
                                   linarith)
    linarith only [e,h₁,h₃,h₄]

omit [Fintype ι] [DecidableEq ι] in
theorem Feas.change (h : Feas P l A S) (hk : k < l) (h₀ : 0 ≤ N)
    (h₁ : ∀ j, j+1 = k → S j ≤ N) (h₂ : N ≤ S (k+1)) (hT : S' k = N) (hT' : ∀ j, j ≠ k → S' j = S j) :
    Feas P l A S' := by
  refine ⟨h.pos,?_,fun j hj => ?_,(hT' l hk.ne').trans h.last⟩
  · by_cases e : k = 0
    · rw [←e,hT]; exact h₀
    · rw [hT' 0 (Ne.symm e)]; exact h.zero
  · by_cases e : j = k
    · rw [e,hT,hT' _ (by omega)]; exact h₂
    by_cases e' : j+1 = k
    · rw [hT' j e,e',hT]; exact h₁ j e'
    · rw [hT' j e,hT' _ e']; exact h.mono j hj

omit [Fintype ι] [DecidableEq ι] in
theorem wt_inv (hw : ∀ i, 0 < w i) (Z : Matrix ι ι ℝ) :
    wt w (wt (fun i => (w i)⁻¹) Z) = Z := by
  ext i j
  have h := (hw i).ne'
  have h' := (hw j).ne'
  simp only [wt,Matrix.of_apply]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem inv_wt (hw : ∀ i, 0 < w i) (Z : Matrix ι ι ℝ) :
    wt (fun i => (w i)⁻¹) (wt w Z) = Z := by
  ext i j
  have h := (hw i).ne'
  have h' := (hw j).ne'
  simp only [wt,Matrix.of_apply]
  field_simp

/-- Second order test in an increasing direction. -/
theorem Best.test_up (h : Best W l δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 < w i) (hk : k < l) (hZ : 0 ≤ Z)
    (hz : Z ≤ cur w S (k+1)-cur w S k) :
    avg l k (fun j => (prec δ A (cur w S) j)⁻¹) Z ≤ dual w (reach l δ P A (cur w S) k) Z := by
  let V := wt (fun i => (w i)⁻¹) Z
  have hV : 0 ≤ V := wt_nn _ hZ
  have hV' : V ≤ S (k+1)-S k := by
    have := wt_mono (fun i => (w i)⁻¹) hz
    rwa [cur,cur,←wt_sub,inv_wt hw] at this
  have h₁ := h.second hδ hP hu hw hk (nonneg_psd.mp hV).isHermitian (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hn : S k ≤ S k+s • V := le_add_of_nonneg_right (smul_nonneg hs.1.le hV)
    refine h.feas.change hk (N := S k+s • V) ((h.feas.nn hk.le).trans hn)
      (fun j hj => (hj ▸ h.feas.mono j (by omega)).trans hn) ?_ (by simp only [bend_self])
      (fun j hj => by rw [bend_ne hj,smul_zero,add_zero])
    have : s • V ≤ V := by
      simpa using smul_le_smul_of_nonneg_right hs.2.le hV
    exact (add_le_add_right (this.trans hV') (S k)).trans_eq (add_sub_cancel _ _))
  rwa [wt_inv hw] at h₁

/-- Second order test in a decreasing direction. -/
theorem Best.test_down (h : Best W l δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (hw : ∀ i, 0 < w i) (hk : k < l) (hZ : 0 ≤ Z)
    (hz : Z ≤ cur w S k) (hz' : ∀ j, j+1 = k → Z ≤ cur w S k-cur w S j) :
    avg l k (fun j => (prec δ A (cur w S) j)⁻¹) Z ≤ dual w (reach l δ P A (cur w S) k) Z := by
  let V := wt (fun i => (w i)⁻¹) Z
  have hV : 0 ≤ V := wt_nn _ hZ
  have hV₀ : V ≤ S k := by
    have := wt_mono (fun i => (w i)⁻¹) hz
    rwa [cur,inv_wt hw] at this
  have hV' (j : ℕ) (hj : j+1 = k) : V ≤ S k-S j := by
    have := wt_mono (fun i => (w i)⁻¹) (hz' j hj)
    rwa [cur,cur,←wt_sub,inv_wt hw] at this
  have h₁ := h.second hδ hP hu hw hk (V := -V) (nonneg_psd.mp hV).isHermitian.neg (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs' : s • V ≤ V := by simpa using smul_le_smul_of_nonneg_right hs.2.le hV
    refine h.feas.change hk (N := S k-s • V) (sub_nonneg.mpr (hs'.trans hV₀))
      (fun j hj => le_sub_comm.mp (hs'.trans (hV' j hj))) ?_
      (by simp only [bend_self,smul_neg,sub_eq_add_neg])
      (fun j hj => by rw [bend_ne hj,smul_zero,add_zero])
    exact (sub_le_self _ (smul_nonneg hs.1.le hV)).trans (h.feas.mono k hk))
  have e : wt w (-V) = (-1:ℝ) • Z := by
    rw [neg_one_smul,←wt_inv hw Z]; ext i j; simp [wt,V]
  rw [e] at h₁
  simpa only [avg,quadratic_scale,dual_scale,neg_one_sq,one_mul] using h₁

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Best.test_down
