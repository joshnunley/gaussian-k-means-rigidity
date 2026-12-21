import JointRegion
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix
open scoped MatrixOrder RealInnerProductSpace
open Matrix
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ}

theorem positive_matrix (hs : Sym P) (hp : PSD P) : 0 ≤ Matrix.of P := by
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simpa only [conjTranspose_apply,of_apply,star_trivial] using hs j i
  intro v
  simpa only [bil,dotProduct,mulVec,Pi.star_apply,star_trivial,of_apply,
    Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using hp v

theorem factor_euclidean (hs : Sym P) (hp : PSD P) :
    ∃ v : ι → EuclideanSpace ℝ ι, ∀ i j, ⟪v i,v j⟫ = P i j := by
  classical
  let W := CFC.sqrt (Matrix.of P)
  have hw : Wᴴ * W = Matrix.of P := by
    have h : W.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
    rw [h.eq]
    exact CFC.sqrt_mul_sqrt_self _ (positive_matrix hs hp)
  refine ⟨fun i => WithLp.toLp 2 (fun j => W j i),fun i j => ?_⟩
  have he := congrArg (fun A : Matrix ι ι ℝ => A i j) hw
  simpa only [PiLp.inner_apply,WithLp.ofLp_toLp,show ∀ a b : ℝ, ⟪a,b⟫ = b*a from fun _ _ => rfl,Matrix.mul_apply,
    conjTranspose_apply,of_apply,star_trivial,mul_comm] using he

theorem factor (hs : Sym P) (hp : PSD P) :
    ∃ v : ι → Space (Fintype.card ι), ∀ i j, ⟪v i,v j⟫ = P i j := by
  classical
  obtain ⟨v,hv⟩ := factor_euclidean hs hp
  let e := Fintype.equivFin ι
  refine ⟨fun i => WithLp.toLp 2 (fun k => v i (e.symm k)),fun i j => ?_⟩
  rw [←hv i j,PiLp.inner_apply,PiLp.inner_apply]
  exact e.symm.sum_comp (fun k => ⟪v i k,v j k⟫)

end Lloyd.Joint
#print axioms Lloyd.Joint.factor
