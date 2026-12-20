import RegularModel
open Set Filter Topology MeasureTheory WithLp
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem iid_kernel (x : ι → ℝ) : kernel (toLp 2 x) = ∏ i, bell (x i) := by
  unfold kernel bell
  rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum,Real.exp_sum]
  simp only [Real.norm_eq_abs,sq_abs]

omit [Nonempty ι] in
theorem iid_integral (f : EuclideanSpace ℝ ι → ℝ) :
    (∫ x, kernel x * f x) =
      ∫ x : ι → ℝ, (∏ i, bell (x i)) * f (toLp 2 x) := by
  rw [← (PiLp.volume_preserving_toLp ι).integral_comp (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
    (fun x => kernel x*f x)]
  simp_rw [iid_kernel]

omit [Nonempty ι] in
theorem iid_normalizer : normalizer (EuclideanSpace ℝ ι) = normalMass ^ (Fintype.card ι) := by
  rw [← kernel_total,← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding kernel]
  simp_rw [iid_kernel]
  exact integral_fintype_prod_volume_eq_pow bell

theorem iid_maximum :
    normalMax ι =
      (∫ x : ι → ℝ, (∏ i, bell (x i)) * Finset.univ.sup' Finset.univ_nonempty x) /
        normalMass ^ Fintype.card ι := by
  rw [normalMax,expectG,iid_normalizer,iid_integral]
  rfl

end Lloyd.Geometry
#print axioms Lloyd.Geometry.iid_maximum
