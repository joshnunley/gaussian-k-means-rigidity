import JointMGF
open ProbabilityTheory Real MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ≥0}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {x y : E}

theorem proj_mgf (x : E) : HasSubgaussianMGF (fun z => ⟪x,z⟫)
    (‖x‖^2).toNNReal (stdGaussian E) := by
  change HasSubgaussianMGF (InnerProductSpace.toDual ℝ E x) _ _
  rw [←HasSubgaussianMGF.id_map_iff (by fun_prop),IsGaussian.map_eq_gaussianReal,
    integral_strongDual_stdGaussian,variance_dual_stdGaussian,
    (InnerProductSpace.toDual ℝ E).norm_map]
  exact normal_mgf _

def rowDiff (x y z : E) : ℝ := |⟪x,z⟫| - |⟪y,z⟫|

omit [FiniteDimensional ℝ E] in
theorem rowDiff_meas (x y : E) : Measurable (rowDiff x y) := by
  unfold rowDiff;fun_prop

theorem rowDiff_even (h : ‖x‖ = ‖y‖) (t : ℝ) :
    mgf (rowDiff x y) (stdGaussian E) t = mgf (rowDiff x y) (stdGaussian E) (-t) := by
  have he := pair_law h h.symm (real_inner_comm y x)
  let F := fun z : ℝ × ℝ => exp (t*(|z.1|-|z.2|))
  have hf : Measurable F := by unfold F;fun_prop
  have hi := congrArg (fun μ : Measure (ℝ × ℝ) => ∫ z, F z ∂μ) he
  change (∫ z, F z ∂(stdGaussian E).map (pairProj x y)) =
    ∫ z, F z ∂(stdGaussian E).map (pairProj y x) at hi
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_map (by fun_prop) hf.aestronglyMeasurable] at hi
  refine hi.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  change exp (t*(|⟪y,z⟫|-|⟪x,z⟫|)) = exp (-t*(|⟪x,z⟫|-|⟪y,z⟫|))
  congr 1;ring

/-- Equal-norm projections exchange in law. The difference of
absolute scores has an MGF dominated by the linear difference. -/
theorem rowDiff_mgf (h : ‖x‖ = ‖y‖) :
    HasSubgaussianMGF (rowDiff x y) (dist x y ^ 2).toNNReal (stdGaussian E) := by
  rw [dist_eq_norm]
  refine symmetric_domination (rowDiff_meas x y) (rowDiff_even h) ?_ (proj_mgf (x-y))
  intro z
  rw [inner_sub_left]
  exact abs_abs_sub_abs_le_abs_sub _ _

end Lloyd.Joint
#print axioms Lloyd.Joint.rowDiff_mgf
