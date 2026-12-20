import SpareTests
import SpanDimension
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}

open Module

variable [Nontrivial ι]

theorem card_eq_dim (ι : Type*) [Fintype ι] [Nontrivial ι] :
    Fintype.card ι = (Fintype.card ι - 1)+1 :=
  (Nat.sub_add_cancel Fintype.card_pos).symm

/-- Every local optimum uses the available affine dimension. -/
theorem local_rank [Nontrivial E] (hm : IsLocalMax gain A) :
    finrank ℝ (vectorSpan ℝ (range A)) = min (finrank ℝ E) (Fintype.card ι-1) := by
  have hd := Submodule.finrank_le (vectorSpan ℝ (range A))
  have hr := finrank_vectorSpan_range_le ℝ A (card_eq_dim ι)
  apply le_antisymm (le_min hd hr)
  by_cases he : finrank ℝ (vectorSpan ℝ (range A)) < finrank ℝ E
  · have ha := distinct_local hm
    have hc := local_centroid ha hm
    obtain ⟨u,hu⟩ := spare_of_rank ha hc he
    obtain ⟨_,_,_,t,ht,hg⟩ := gaussian_rigidity ha hc (spare_tests ha hm hu)
    exact (min_le_right ..).trans ((affineIndependent_iff_le_finrank_vectorSpan
      ℝ A (card_eq_dim ι)).mp (gram_affine ht hg))
  exact (min_le_left ..).trans (le_of_not_gt he)

/-- Classification at and above the dimension threshold. -/
theorem local_classification (hd : Fintype.card ι - 1 ≤ finrank ℝ E)
    (hm : IsLocalMax gain A) :
    AffineIndependent ℝ A ∧ Centroidal A ∧
    (∀ i j, faceMatrix A i j = cellMass A i * cellMass A j) ∧
    (∀ i, cellMass A i = 1/(Fintype.card ι : ℝ)) ∧
    (∑ i, A i = 0) ∧ ∃ t : ℝ, 0 < t ∧ simplexGram A t := by
  have hp : 0 < finrank ℝ E := by
    have hk := Fintype.one_lt_card (α:=ι)
    omega
  let : Nontrivial E := Module.finrank_pos_iff.mp hp
  have hf : AffineIndependent ℝ A := by
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ A (card_eq_dim ι),local_rank hm,
      min_eq_right hd]
  have hc := local_centroid hf.injective hm
  exact ⟨hf,hc,affine_matrix hf hc,affine_rigidity hf hc⟩

end Lloyd.Geometry
#print axioms Lloyd.Geometry.local_rank
#print axioms Lloyd.Geometry.local_classification
