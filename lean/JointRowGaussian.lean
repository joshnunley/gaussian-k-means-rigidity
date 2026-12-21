import JointRowMoment
open scoped NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {d : ℕ} {V : ι → Space d}
    {A : κ → ι → Space d}

theorem projection_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) :
    (∫ z, ⟪v,z⟫ ∂stdGaussian E) = 0 :=
  integral_strongDual_stdGaussian (InnerProductSpace.toDual ℝ E v)

theorem gaussian_row_law (hw : ∀ i, 0 ≤ w i) (ha : ∀ s i, ‖A s i‖ = 1)
    {u : κ → EuclideanSpace ℝ κ} (hu : ∀ s t, ⟪u s,u t⟫ = fieldGram w A s t) :
    RowLaw (stdGaussian (EuclideanSpace ℝ κ)) (fun z s => ⟪u s,z⟫) (fieldGram w A)
      (momentBound (∑ i, w i)) := by
  have hg (i : κ) : HasSubgaussianMGF (fun z => ⟪u i,z⟫) (2*(∑ j, w j)^2).toNNReal
      (stdGaussian (EuclideanSpace ℝ κ)) := by
    apply mgf_enlarge (proj_mgf (u i))
    rw [coe_toNNReal _ (by positivity),coe_toNNReal _ (by positivity)]
    apply (pow_le_pow_left₀ (norm_nonneg _) (field_norm hw ha hu i) 2).trans
    linarith only [sq_nonneg (∑ j, w j)]
  have h (i : κ) := abs_moment (by fun_prop) (hg i)
  exact ⟨by fun_prop,fun i => (proj_mgf _).integrable,fun i j => projection_integrable _ _,
    fun i => projection_zero _,fun i j => (projection_gram _ _).trans (hu i j),
    fun i => (h i).1,fun i => (h i).2⟩

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.gaussian_row_law
