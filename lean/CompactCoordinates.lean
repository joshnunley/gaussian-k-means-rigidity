import OptimalClassification
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Module
variable [Fintype ι] [DecidableEq ι]

/-- Zero padding in an arbitrary orthonormal basis. -/
def coordinates {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ E) (f : κ ↪ ι) (x : E) :=
  ∑ r, ⟪b r,x⟫ • unitAxis (f r)

theorem coordinate_inner {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E)
    (f : κ ↪ ι) (x y : E) :
    ⟪coordinates b f x,coordinates b f y⟫ = ⟪x,y⟫ := by
  classical
  rw [coordinates,sum_inner,← b.sum_inner_mul_inner x y]
  apply Finset.sum_congr rfl
  intro r _
  rw [real_inner_smul_left,coordinates,inner_sum,real_inner_comm x (b r)]
  simp [real_inner_smul_right,unit_cross]

omit [DecidableEq ι] in
theorem compress [FiniteDimensional ℝ E] (A : ι → E) :
    ∃ B : ι → EuclideanSpace ℝ ι, ∀ i j, ⟪B i,B j⟫ = ⟪A i,A j⟫ := by
  classical
  let V := Submodule.span ℝ (range A)
  let a (i : ι) : V := ⟨A i,Submodule.subset_span (mem_range_self i)⟩
  have h : Fintype.card (Fin (finrank ℝ V)) ≤ Fintype.card ι := by
    rw [Fintype.card_fin]
    exact finrank_range_le_card A
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let b := stdOrthonormalBasis ℝ V
  exact ⟨fun i => coordinates b f (a i),fun i j => coordinate_inner b f (a i) (a j)⟩

end Lloyd.Geometry
#print axioms Lloyd.Geometry.compress
