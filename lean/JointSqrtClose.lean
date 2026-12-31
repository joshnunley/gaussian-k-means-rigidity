import JointDualSteps
import Mathlib.Algebra.Order.Chebyshev
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H M T : Matrix ι ι ℝ} {e κ : ℝ}

omit [DecidableEq ι] in
theorem bil_dot (M : Matrix ι ι ℝ) (x : ι → ℝ) : bil (fun i j => M i j) x x = x ⬝ᵥ M *ᵥ x := by
  simp only [bil,dotProduct,mulVec,mul_sum,mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
theorem form_cap (h : ∀ i j, |M i j| ≤ e) (x : ι → ℝ) :
    |x ⬝ᵥ M *ᵥ x| ≤ Fintype.card ι*e*(x ⬝ᵥ x) := by
  rcases isEmpty_or_nonempty ι with hi|hi
  · simp [dotProduct]
  have he : 0 ≤ e := (abs_nonneg _).trans (h (Classical.arbitrary ι) (Classical.arbitrary ι))
  have h₁ : |x ⬝ᵥ M *ᵥ x| ≤ e*(∑ i, |x i|)^2 := by
    simp only [dotProduct,mulVec,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sq,sum_mul_sum,mul_sum]
    refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right (h i j) (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))]
  have h₂ := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |x i|)
  simp only [sq_abs,card_univ] at h₂
  have h₃ : x ⬝ᵥ x = ∑ i, x i^2 := sum_congr rfl fun i _ => (sq _).symm
  rw [h₃]
  nlinarith [mul_le_mul_of_nonneg_left h₂ he]

omit [DecidableEq ι] in
/-- Eigenvalue bound for the difference of two positive square roots. -/
theorem eigen_cap (hS : A.PosSemidef) (hT : B.PosSemidef)
    (h : ∀ i j, |(A*A-B*B) i j| ≤ e) {x : ι → ℝ} (hx : (A-B) *ᵥ x = κ • x) (hn : x ⬝ᵥ x = 1) :
    κ^2 ≤ Fintype.card ι*e := by
  have ha : 0 ≤ x ⬝ᵥ A *ᵥ x := by simpa using hS.dotProduct_mulVec_nonneg x
  have hb : 0 ≤ x ⬝ᵥ B *ᵥ x := by simpa using hT.dotProduct_mulVec_nonneg x
  have hA := hS.isHermitian
  have hB := hT.isHermitian
  have h₁ : x ⬝ᵥ A *ᵥ x-x ⬝ᵥ B *ᵥ x = κ := by
    rw [←dotProduct_sub,←sub_mulVec,hx,dotProduct_smul,hn,smul_eq_mul,mul_one]
  have swap {N : Matrix ι ι ℝ} (hN : N.IsHermitian) (y z : ι → ℝ) : y ⬝ᵥ N *ᵥ z = N *ᵥ y ⬝ᵥ z := by
    rw [dotProduct_mulVec,←mulVec_transpose]
    have : Nᵀ = N := by simpa using hN.eq
    rw [this]
  have h₂ : x ⬝ᵥ (A*A-B*B) *ᵥ x = κ*(x ⬝ᵥ A *ᵥ x+x ⬝ᵥ B *ᵥ x) := by
    have e₁ : A*A-B*B = A*(A-B)+(A-B)*B := by rw [Matrix.mul_sub,Matrix.sub_mul]; abel
    rw [e₁,add_mulVec,dotProduct_add,←mulVec_mulVec,←mulVec_mulVec,hx,mulVec_smul,dotProduct_smul,
      swap (hA.sub hB) x (B *ᵥ x),hx,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring
  have h₃ := form_cap h x
  rw [h₂,hn,mul_one,abs_mul,abs_of_nonneg (add_nonneg ha hb)] at h₃
  refine le_trans ?_ h₃
  rw [←sq_abs,sq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [←h₁]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Columns of the difference of two square roots. -/
theorem root_close (hS : A.PosSemidef) (hT : B.PosSemidef)
    (h : ∀ i j, |(A*A-B*B) i j| ≤ e) (i : ι) :
    ∑ j, (A j i-B j i)^2 ≤ Fintype.card ι*e := by
  let H := A-B
  have hH : H.IsHermitian := hS.isHermitian.sub hT.isHermitian
  let u := hH.eigenvectorBasis
  have hu (k : ι) : (u k : EuclideanSpace ℝ ι).ofLp ⬝ᵥ (u k).ofLp = 1 := by
    have h₁ := u.orthonormal.1 k
    have h₂ : ⟪u k,u k⟫ = 1 := by rw [real_inner_self_eq_norm_sq,h₁,one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at h₂
  have hk (k : ι) : hH.eigenvalues k^2 ≤ Fintype.card ι*e := by
    refine eigen_cap hS hT h ?_ (hu k)
    exact hH.mulVec_eigenvectorBasis k
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => H j i
  have h₁ : ∑ j, (A j i-B j i)^2 = ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun j _ => by rw [Real.norm_eq_abs,sq_abs]; rfl
  have h₂ (k : ι) : ⟪u k,x⟫ = hH.eigenvalues k*(u k).ofLp i := by
    have h₃ := congrFun (hH.mulVec_eigenvectorBasis k) i
    rw [Pi.smul_apply,smul_eq_mul] at h₃
    rw [←h₃,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [x,star_trivial,dotProduct,mulVec]
    exact sum_congr rfl fun j _ => by rw [matSym hH j i]
  have h₃ : ∑ k, ((u k).ofLp i)^2 = 1 := by
    have := u.sum_sq_norm_inner_right (EuclideanSpace.single i (1:ℝ))
    simpa [EuclideanSpace.inner_single_right] using this
  rw [h₁,←u.sum_sq_norm_inner_right x]
  calc _ = ∑ k, hH.eigenvalues k^2*((u k).ofLp i)^2 :=
        sum_congr rfl fun k _ => by rw [h₂,Real.norm_eq_abs,sq_abs,mul_pow]
    _ ≤ ∑ k, Fintype.card ι*e*((u k).ofLp i)^2 :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hk k) (sq_nonneg _)
    _ = _ := by rw [←mul_sum,h₃,mul_one]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.root_close
