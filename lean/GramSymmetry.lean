import GaussianObjective
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped InnerProductSpace
open Submodule

theorem align_finite {A B : ι → E} (hg : ∀ i j, ⟪A i,A j⟫ = ⟪B i,B j⟫)
    (S : Finset ι) : ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i ∈ S, T (A i) = B i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ..,fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i S _ ih =>
    obtain ⟨T,hT⟩ := ih
    have he : ‖T (A i)‖ = ‖B i‖ := by
      have h := hg i i
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
      rw [T.norm_map]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    let K := (ℝ ∙ (T (A i) - B i))ᗮ
    refine ⟨T.trans K.reflection,fun j hj => ?_⟩
    rw [LinearIsometryEquiv.trans_apply]
    rcases Finset.mem_insert.mp hj with h|h
    · subst j; exact reflection_sub he
    rw [hT j h]
    refine K.reflection_mem_subspace_eq_self ?_
    rw [mem_orthogonal_singleton_iff_inner_right,inner_sub_left,← hT j h,
      T.inner_map_map,hT j h,hg,sub_self]

theorem align [Fintype ι] {A B : ι → E} (hg : ∀ i j, ⟪A i,A j⟫ = ⟪B i,B j⟫) :
    ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i, T (A i) = B i := by
  obtain ⟨T,hT⟩ := align_finite hg Finset.univ
  exact ⟨T,fun i => hT i (Finset.mem_univ _)⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [Nonempty ι]

theorem gram_revenue {A B : ι → E} (hg : ∀ i j, ⟪A i,A j⟫ = ⟪B i,B j⟫) (z : ι → ℝ) :
    revenue A z = revenue B z := by
  obtain ⟨T,hT⟩ := align hg
  have he := T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
    (fun x => kernel x * topScore B z x)
  rw [revenue,revenue,expectG,expectG,← he]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [kernel,topScore,score,T.norm_map,← hT,T.inner_map_map]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.align
#print axioms Lloyd.Geometry.gram_revenue
