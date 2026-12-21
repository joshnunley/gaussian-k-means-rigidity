import JointProfileLayer
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Heat
variable {d : ℕ} {κ : Type} [Fintype κ] {V : κ → ι → Space d}
    {F : Flow κ a} {D : κ → κ → ℝ} {c r : ℝ}

theorem young (hA : A.PosDef) (v x : ι → ℝ) :
    x ⬝ᵥ v ≤ (v ⬝ᵥ A *ᵥ v)/2 + energy A x := by
  have hi : A *ᵥ A⁻¹ *ᵥ x = x := by
    rw [mulVec_mulVec,mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),one_mulVec]
  have he : (A⁻¹ *ᵥ x) ⬝ᵥ A *ᵥ v = x ⬝ᵥ v := by
    rw [symmetric hA,hi,dotProduct_comm]
  let z := v-A⁻¹ *ᵥ x
  have hn : 0 ≤ z ⬝ᵥ A *ᵥ z := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg z
  unfold z at hn
  rw [mulVec_sub,hi,sub_dotProduct,dotProduct_sub,dotProduct_sub,he,dotProduct_comm v x,
    dotProduct_comm (A⁻¹ *ᵥ x) x] at hn
  unfold energy
  linarith only [hn]

omit [Fintype κ] [DecidableEq ι] in
theorem rows_identity (V : κ → ι → Space d) (A : Matrix ι ι ℝ) (s : κ) :
    (∑ k : Fin d, (fun i => V s i k) ⬝ᵥ A *ᵥ (fun i => V s i k)) =
      pairing (cross (V s) (V s)) A := by
  unfold Trial.pairing mulVec dotProduct
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [cross,PiLp.inner_apply,show ∀ a b : ℝ, ⟪a,b⟫ = b*a from fun _ _ => rfl,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype κ] in
theorem young_sum (hA : A.PosDef) (V : κ → ι → Space d) (s : κ) (W : Rows ι d) :
    input V W s ≤ d*pairing (cross (V s) (V s)) A/2 + ∑ k, energy A (W k) := by
  rw [input,Finset.sum_apply,←rows_identity V A s,mul_sum,sum_div,←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have h := young hA (√(d:ℝ) • (fun i => V s i k)) (W k)
  rw [dotProduct_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,←mul_assoc,←sq,sq_sqrt (by positivity)] at h
  exact h

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.young_sum
