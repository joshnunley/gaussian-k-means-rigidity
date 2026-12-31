import JointDualOrder
open Real Finset Matrix Filter Topology
open scoped MatrixOrder
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {δ t : ℝ} {w : ι → ℝ}
  {A P Q R S T : Matrix ι ι ℝ}

/-- Conjugation by the diagonal matrix of the weights. -/
def wt (w : ι → ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => w i*w j*S i j
/-- Sign correlations of a Gram matrix. -/
def Kmat (P : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => K (P i j)

omit [Fintype ι] [DecidableEq ι] in
theorem G_wt (w : ι → ℝ) (P : Matrix ι ι ℝ) : G w P = wt w (Kmat P) := rfl

theorem wt_eq (w : ι → ℝ) (S : Matrix ι ι ℝ) : wt w S = diagonal w*S*diagonal w := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,wt,Matrix.of_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem wt_sub (w : ι → ℝ) (S T : Matrix ι ι ℝ) : wt w (S-T) = wt w S-wt w T := by
  ext i j; simp only [wt,Matrix.of_apply,Matrix.sub_apply]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem wt_zero (w : ι → ℝ) : wt w (0 : Matrix ι ι ℝ) = 0 := by
  ext i j; simp [wt]

theorem wt_nn (w : ι → ℝ) (h : 0 ≤ S) : 0 ≤ wt w S := by
  rw [wt_eq]
  exact nonneg_psd.mpr (sandwich (nonneg_psd.mp h) (isHermitian_diagonal w))

theorem wt_mono (w : ι → ℝ) (h : S ≤ T) : wt w S ≤ wt w T := by
  rw [←sub_nonneg,←wt_sub]
  exact wt_nn w (sub_nonneg.mpr h)

omit [Fintype ι] [DecidableEq ι] in
theorem wt_herm (w : ι → ℝ) (h : S.IsHermitian) : (wt w S).IsHermitian := by
  ext i j
  simp only [wt,Matrix.of_apply,conjTranspose_apply,star_trivial,matSym h j i,mul_comm (w j)]

omit [DecidableEq ι] in
theorem Kmat_mono (hp : 0 ≤ P) (h : P ≤ Q) (hd : ∀ i, Q i i ≤ 1) : Kmat P ≤ Kmat Q := by
  have hP := nonneg_psd.mp hp
  have hQ := nonneg_psd.mp (hp.trans h)
  rw [←sub_nonneg]
  refine positive_matrix (P := fun i j => K (Q i j)-K (P i j)) ?_
    (kernel_order (matSym hP.isHermitian) (matSym hQ.isHermitian) (matPSD hP)
      (matPSD (nonneg_psd.mp (sub_nonneg.mpr h))) hd)
  intro i j
  simp only [matSym hP.isHermitian i j,matSym hQ.isHermitian i j]

omit [Fintype ι] [DecidableEq ι] in
theorem Kmat_zero : Kmat (0 : Matrix ι ι ℝ) = 0 := by ext i j; simp [Kmat,K_zero]

omit [DecidableEq ι] in
theorem Kmat_nn (hp : 0 ≤ P) (hd : ∀ i, P i i ≤ 1) : 0 ≤ Kmat P := by
  have h := Kmat_mono le_rfl hp hd
  rwa [Kmat_zero] at h

/-- Nonsingular correlation matrices. -/
structure Corr (P : Matrix ι ι ℝ) : Prop where
  pos : P.PosDef
  unit : ∀ i, P i i = 1

/-- Competitors at fixed rates: an initial precision and an increasing path of
sign correlations with the prescribed end. -/
structure Feas (P : Matrix ι ι ℝ) (l : ℕ) (A : Matrix ι ι ℝ) (S : ℕ → Matrix ι ι ℝ) : Prop where
  pos : A.PosDef
  zero : 0 ≤ S 0
  mono : ∀ k < l, S k ≤ S (k+1)
  last : S l = Kmat P

/-- The current gradient path. -/
def cur (w : ι → ℝ) (S : ℕ → Matrix ι ι ℝ) (k : ℕ) := wt w (S k)

namespace Feas
variable {S : ℕ → Matrix ι ι ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem le (h : Feas P l A S) {j k : ℕ} (hj : j ≤ k) (hk : k ≤ l) : S j ≤ S k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.mono k (by omega))

omit [Fintype ι] [DecidableEq ι] in
theorem nn (h : Feas P l A S) {k : ℕ} (hk : k ≤ l) : 0 ≤ S k :=
  h.zero.trans (h.le (Nat.zero_le k) hk)

omit [DecidableEq ι] in
theorem bound (h : Feas P l A S) (hu : ∀ i, P i i = 1) {k : ℕ} (hk : k ≤ l) (i j : ι) :
    |S k i j| ≤ 1 := by
  have hp := nonneg_psd.mp (h.nn hk)
  refine (matPSD hp).entry_le (matSym hp.isHermitian) (fun a => ?_) i j
  have hd := (matPSD (nonneg_psd.mp (sub_nonneg.mpr (h.le hk le_rfl)))).diagonal a
  rw [h.last,Matrix.sub_apply,Kmat,Matrix.of_apply,hu a,K_one] at hd
  linarith

theorem step (h : Feas P l A S) (hδ : 0 ≤ δ) (w : ι → ℝ) {k : ℕ} (hk : k < l) :
    prec δ A (cur w S) k ≤ prec δ A (cur w S) (k+1) := by
  rw [prec_succ]
  exact le_add_of_nonneg_right (smul_nonneg (by positivity)
    (sub_nonneg.mpr (wt_mono w (h.mono k hk))))

theorem incr (h : Feas P l A S) (hδ : 0 ≤ δ) (w : ι → ℝ) {j k : ℕ} (hj : j ≤ k) (hk : k ≤ l) :
    prec δ A (cur w S) j ≤ prec δ A (cur w S) k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.step hδ w (by omega))

theorem base (h : Feas P l A S) (hδ : 0 ≤ δ) (w : ι → ℝ) {k : ℕ} (hk : k ≤ l) :
    A ≤ prec δ A (cur w S) k := by
  simpa using h.incr hδ w (Nat.zero_le k) hk

theorem prec_pos (h : Feas P l A S) (hδ : 0 ≤ δ) (w : ι → ℝ) {k : ℕ} (hk : k ≤ l) :
    (prec δ A (cur w S) k).PosDef := PosDef_mono h.pos (h.base hδ w hk)

end Feas

/-- Weighted sum of the scalar conjugates. -/
def psum (w : ι → ℝ) (S : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, w i*w j*psi (S i j)

/-- The comparison bound, twice the weighted score, without the last log determinant. -/
def value (l : ℕ) (δ : ℝ) (P : Matrix ι ι ℝ) (w : ι → ℝ) (A : Matrix ι ι ℝ)
    (S : ℕ → Matrix ι ι ℝ) : ℝ :=
  total l δ P A (cur w S) - δ*l*psum w (S l)+δ*∑ k ∈ range l, psum w (S k)

/-- The covariance reached after step j. -/
def reach (l : ℕ) (δ : ℝ) (P A : Matrix ι ι ℝ) (U : ℕ → Matrix ι ι ℝ) (j : ℕ) : Matrix ι ι ℝ :=
  P-δ⁻¹ • tail l (fun k => (prec δ A U k)⁻¹) j

def curD (w w' : ι → ℝ) (S S' : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (w' i*w j+w i*w' j)*S i j+w i*w j*S' i j

def psumD (w w' : ι → ℝ) (S S' : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, ((w' i*w j+w i*w' j)*psi (S i j)+w i*w j*(back (S i j)*S' i j))

theorem value_deriv {w : ℝ → ι → ℝ} {A : ℝ → Matrix ι ι ℝ} {S : ℝ → ℕ → Matrix ι ι ℝ}
    {w' : ι → ℝ} {A' : Matrix ι ι ℝ} {S' : ℕ → Matrix ι ι ℝ}
    (hw : ∀ i, HasDerivAt (fun s => w s i) (w' i) t) (hA : matDeriv A A' t)
    (hS : ∀ k, matDeriv (fun s => S s k) (S' k) t)
    (h : ∀ k < l, (prec δ (A t) (cur (w t) (S t)) k).det ≠ 0) (hl : 0 < l) (hδ : δ ≠ 0)
    (P : Matrix ι ι ℝ) :
    HasDerivAt (fun s => value l δ P (w s) (A s) (S s))
      (Matrix.trace ((reach l δ P (A t) (cur (w t) (S t)) 0-(A t)⁻¹*cur (w t) (S t) 0*(A t)⁻¹)*A')
        + δ*l*(Matrix.trace (P*curD (w t) w' (S t l) (S' l))-psumD (w t) w' (S t l) (S' l))
        - δ*∑ j ∈ range l, (Matrix.trace (reach l δ P (A t) (cur (w t) (S t)) j*
            curD (w t) w' (S t j) (S' j))-psumD (w t) w' (S t j) (S' j))) t := by
  have hp (i j : ι) : HasDerivAt (fun s => w s i*w s j) (w' i*w t j+w t i*w' j) t := (hw i).mul (hw j)
  have hU (k : ℕ) : matDeriv (fun s => cur (w s) (S s) k) (curD (w t) w' (S t k) (S' k)) t := by
    intro i j
    exact (hp i j).mul (hS k i j)
  have hs (k : ℕ) : HasDerivAt (fun s => psum (w s) (S s k)) (psumD (w t) w' (S t k) (S' k)) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact (hp i j).mul ((psi_deriv _).comp t (hS k i j))
  have h₁ := total_deriv (δ := δ) hA hU h hl hδ P
  have h₂ := (h₁.fun_sub ((hs l).const_mul (δ*l))).fun_add
    ((HasDerivAt.fun_sum (u := range l) fun k _ => hs k).const_mul δ)
  refine h₂.congr_deriv ?_
  simp only [reach,sum_sub_distrib,sub_right_comm P (δ⁻¹ • _)]
  ring

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.value_deriv
