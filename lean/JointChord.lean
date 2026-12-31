import JointWalk
import JointDualUniform
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B D M N P Q X : Matrix ι ι ℝ} {w : ι → ℝ} {e : ℝ}

/-- The columns of a matrix as vectors. -/
def feat (M : Matrix ι ι ℝ) (i : ι) : Space (Fintype.card ι) :=
  WithLp.toLp 2 fun k => M ((Fintype.equivFin ι).symm k) i

omit [DecidableEq ι] in
theorem feat_inner (M N : Matrix ι ι ℝ) (i j : ι) : ⟪feat M i,feat N j⟫ = (Mᵀ*N) i j := by
  rw [PiLp.inner_apply,Matrix.mul_apply]
  refine ((Fintype.equivFin ι).symm.sum_comp (fun k => ⟪M k i,N k j⟫)).trans ?_
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem root_mul (h : 0 ≤ A) : (CFC.sqrt A)ᵀ*CFC.sqrt A = A := by
  have hs : (CFC.sqrt A).IsHermitian := (nonneg_psd.mp (CFC.sqrt_nonneg A)).isHermitian
  have : (CFC.sqrt A)ᵀ = CFC.sqrt A := by simpa using hs.eq
  rw [this,CFC.sqrt_mul_sqrt_self A h]

/-- A chord cut into many equal pieces. The gain is the trace density of X D
up to the error of the gradient increments. -/
theorem chord_walk (hQ : 0 ≤ Q) (hX : 0 ≤ X) (hd : ∀ i, (Q+X) i i ≤ 1) (hD : D.PosDef)
    (hw : ∀ i, 0 < w i) (l : ℕ)
    (he : ∀ n ≤ l, ∀ i j, |(G w (Q+(((n+1:ℕ):ℝ)/(l+1:ℕ)) • X)-G w (Q+((n:ℝ)/(l+1:ℕ)) • X)-
      (1/((l+1:ℕ):ℝ)) • (D*X*D)) i j| ≤ e) :
    ∃ g : ι → ℝ, Walk (Fintype.card ι) Q (Q+X) g ∧ ∀ i,
      ((l:ℝ)/(l+1:ℕ)*(X*D) i i-√((l+1:ℕ):ℝ)*√(X i i)*√(Fintype.card ι*e))/w i ≤ g i := by
  let c : ℝ := ((l+1:ℕ):ℝ)
  have hc : 0 < c := by positivity
  let M := D*X*D
  have hM : 0 ≤ M := nonneg_psd.mpr (sandwich (nonneg_psd.mp hX) hD.isHermitian)
  let W := CFC.sqrt M
  have hW : Wᵀ*W = M := root_mul hM
  have hWp : W.PosSemidef := nonneg_psd.mp (CFC.sqrt_nonneg M)
  have hWh : Wᵀ = W := by simpa using hWp.isHermitian.eq
  have hDh : (D⁻¹)ᵀ = D⁻¹ := by simpa using hD.inv.isHermitian.eq
  let F := W*D⁻¹
  have hF : Fᵀ*F = X := by
    rw [transpose_mul,hDh,Matrix.mul_assoc,←Matrix.mul_assoc Wᵀ,hW]
    simp only [M,Matrix.mul_assoc]
    rw [mul_nonsing_inv _ (PosDef.unit hD),mul_one,←Matrix.mul_assoc,
      nonsing_inv_mul _ (PosDef.unit hD),one_mul]
  have hFW : Fᵀ*W = X*D := by
    rw [transpose_mul,hDh,Matrix.mul_assoc,hW]
    simp only [M]
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,nonsing_inv_mul _ (PosDef.unit hD),one_mul]
  let p := fun n : ℕ => Q+((n:ℝ)/c) • X
  let Y := fun n : ℕ => G w (p (n+1))-G w (p n)
  have hY (n : ℕ) (hn : n ≤ l) : 0 ≤ Y n := by
    refine sub_nonneg.mpr ?_
    rw [G_wt,G_wt]
    refine wt_mono w (Kmat_mono (add_nonneg hQ (smul_nonneg (by positivity) hX)) ?_ fun i => ?_)
    · refine add_le_add le_rfl (smul_le_smul_of_nonneg_right ?_ hX)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hc.le
    · have h₁ : ((n+1:ℕ):ℝ)/c ≤ 1 := by
        rw [div_le_one hc]; exact Nat.cast_le.mpr (by omega)
      have h₂ := (matPSD (nonneg_psd.mp hX)).diagonal i
      have h₃ := hd i
      simp only [p,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h₃ ⊢
      nlinarith
  let V := fun n => CFC.sqrt (Y n)
  let R : ℕ → ι → Space (Fintype.card ι) := fun n i => if n ≤ l then (√c)⁻¹ • feat F i else 0
  let S : ℕ → ι → Space (Fintype.card ι) := fun n i => (w i)⁻¹ • feat (V n) i
  have hcc : (√c)⁻¹*(√c)⁻¹ = 1/c := by rw [←mul_inv,mul_self_sqrt hc.le,one_div]
  have hR (n : ℕ) (hn : n ≤ l+1) (i j : ι) : gram R n i j = (n:ℝ)/c*X i j := by
    have : gram R n i j = ∑ k ∈ range n, 1/c*X i j := sum_congr rfl fun k hk => by
      have hk : k ≤ l := by have := mem_range.mp hk; omega
      simp only [R,if_pos hk]
      rw [real_inner_smul_left,real_inner_smul_right,feat_inner,hF,←mul_assoc,hcc]
    rw [this,sum_const,card_range,nsmul_eq_mul]; ring
  have hp (n : ℕ) (hn : n ≤ l+1) (i j : ι) : Q i j+gram R n i j = p n i j := by
    rw [hR n hn]; rfl
  refine ⟨fun i => gain R S (l+1) i,⟨l+1,R,S,fun n hn i => if_neg (by omega),fun i j => ?_,
    fun n hn i j => ?_,fun i => rfl⟩,fun i => ?_⟩
  · rw [hR _ le_rfl,div_self hc.ne',one_mul]; rfl
  · rw [hp n (by omega),hp (n+1) (by omega)]
    simp only [S]
    rw [real_inner_smul_left,real_inner_smul_right,feat_inner,root_mul (hY n (by omega))]
    have h₁ := (hw i).ne'
    have h₂ := (hw j).ne'
    simp only [Y,Matrix.sub_apply,G,grad,Matrix.of_apply]
    field_simp
  · have hterm (n : ℕ) (hn : n < l) :
        ((√c)⁻¹*((√c)⁻¹*(X*D) i i-√(X i i)*√(Fintype.card ι*e)))/w i ≤ ⟪R (n+1) i,S n i⟫ := by
      have h₁ : ⟪R (n+1) i,S n i⟫ = ((√c)⁻¹*(Fᵀ*V n) i i)/w i := by
        simp only [R,S,if_pos (show n+1 ≤ l by omega)]
        rw [real_inner_smul_left,real_inner_smul_right,feat_inner]; ring
      rw [h₁]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hw i).le
      have h₂ : ∑ j, (V n j i-((√c)⁻¹ • W) j i)^2 ≤ Fintype.card ι*e := by
        refine root_close (nonneg_psd.mp (CFC.sqrt_nonneg _)) (hWp.smul (by positivity)) ?_ i
        intro a b
        have h₃ := he n (by omega) a b
        have h₄ : V n*V n = Y n := CFC.sqrt_mul_sqrt_self _ (hY n (by omega))
        have h₅ : ((√c)⁻¹ • W)*((√c)⁻¹ • W) = (1/c) • M := by
          rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hcc]
          nth_rw 1 [←hWh]
          rw [hW]
        rw [h₄,h₅]
        exact h₃
      have h₃ : ∑ j, F j i^2 = X i i := by
        rw [←hF,Matrix.mul_apply]
        exact sum_congr rfl fun j _ => by rw [transpose_apply,sq]
      have h₄ : (Fᵀ*V n) i i-(√c)⁻¹*(X*D) i i = ∑ j, F j i*(V n j i-((√c)⁻¹ • W) j i) := by
        rw [←hFW,Matrix.mul_apply,Matrix.mul_apply,mul_sum,←sum_sub_distrib]
        exact sum_congr rfl fun j _ => by
          rw [transpose_apply,Matrix.smul_apply,smul_eq_mul]; ring
      have h₅ := sum_mul_sq_le_sq_mul_sq univ (fun j => F j i) (fun j => V n j i-((√c)⁻¹ • W) j i)
      rw [h₃] at h₅
      have hx : 0 ≤ X i i := (matPSD (nonneg_psd.mp hX)).diagonal i
      have h₆ := h₅.trans (mul_le_mul_of_nonneg_left h₂ hx)
      have h₇ := abs_le_sqrt h₆
      rw [sqrt_mul hx] at h₇
      have h₈ := (abs_le.mp h₇).1
      rw [←h₄] at h₈
      linarith only [h₈]
    have hlast : R (l+1) i = 0 := if_neg (by omega)
    change _ ≤ ∑ n ∈ range (l+1), ⟪R (n+1) i,S n i⟫
    rw [sum_range_succ,hlast,inner_zero_left,add_zero]
    refine le_trans ?_ (sum_le_sum fun n hn => hterm n (mem_range.mp hn))
    rw [sum_const,card_range,nsmul_eq_mul,←mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hw i).le
    have h₁ : (l:ℝ)*((√c)⁻¹*((√c)⁻¹*(X*D) i i-√(X i i)*√(Fintype.card ι*e))) =
        (l:ℝ)/c*(X*D) i i-(l:ℝ)*(√c)⁻¹*(√(X i i)*√(Fintype.card ι*e)) := by
      have : (l:ℝ)/c = l*((√c)⁻¹*(√c)⁻¹) := by rw [hcc]; ring
      rw [this]; ring
    rw [h₁]
    refine sub_le_sub_left ?_ _
    rw [mul_assoc (√((l+1:ℕ):ℝ))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [←div_eq_mul_inv,div_le_iff₀ (sqrt_pos_of_pos hc)]
    change (l:ℝ) ≤ √c*√c
    rw [mul_self_sqrt hc.le]
    exact Nat.cast_le.mpr (Nat.le_succ l)

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.chord_walk
