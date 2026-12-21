import JointForecastLinear
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ}

/-- The residual after linear regression has a positive semidefinite Gram.
No nonsingularity or strict upper bound on the diagonal is needed. -/
theorem kernel_linear (hs : Sym P) (hp : PSD P) (hu : ∀ i, P i i ≤ 1) :
    PSD (fun i j => K (P i j) - center^2 * P i j) := by
  obtain ⟨v,hv⟩ := factor_euclidean hs hp
  let E := EuclideanSpace ℝ ι
  let μ := stdGaussian E
  let g := fun (i : ι) (z : E) => ⟪v i,z⟫
  let f := fun (i : ι) (z : E) => forecast (1-P i i) (g i z)
  let r := fun (i : ι) (z : E) => f i z - center*g i z
  have h (i j : ι) : Signal μ (g i) (g j) (P i i) (P j j) (P i j) := by
    have he := signal_proj (v i) (v j)
    rwa [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,hv,hv,hv] at he
  have e (i j : ι) : (∫ z, f i z * g j z ∂μ) = center * P i j :=
    (h i j).predict_linear (hu i) ((hp.entries hs i j).trans
      (mul_le_of_le_one_left (hp.diagonal j) (hu i))) (proj_mgf _).integrable
  have hi (i j : ι) : Integrable (fun z => f i z * f j z) μ :=
    forecast_prod_integrable (h i j).first (h i j).second _ _
  have hj (i j : ι) : Integrable (fun z => center*(f i z * g j z)) μ :=
    (forecast_cross_int (v i) (v j) _).const_mul _
  have hk (i j : ι) : Integrable (fun z => center^2*(g i z * g j z)) μ :=
    (projection_integrable (v i) (v j)).const_mul _
  have ha (i j : ι) (z : E) : r i z * r j z =
      (f i z*f j z - center*(f i z*g j z)) -
      (center*(f j z*g i z) - center^2*(g i z*g j z)) := by unfold r;ring
  have hr (i j : ι) : Integrable (fun z => r i z*r j z) μ := by
    simp_rw [ha]
    exact ((hi i j).sub (hj i j)).sub ((hj j i).sub (hk i j))
  have he (i j : ι) : (∫ z, r i z*r j z ∂μ) = K (P i j) - center^2*P i j := by
    have he₁ : (∫ z, f i z * f j z ∂μ) = K (P i j) :=
      (h i j).forecast_gram (hu i) (hu j) (hp.entry_le hs hu i j)
    have he₂ : (∫ z, g i z * g j z ∂μ) = P i j :=
      (projection_gram (v i) (v j)).trans (hv i j)
    have ht := integral_sub ((hi i j).sub (hj i j)) ((hj j i).sub (hk i j))
    simp only [Pi.sub_apply] at ht
    simp_rw [ha]
    rw [ht,integral_sub (hi i j) (hj i j),integral_sub (hj j i) (hk i j),
      integral_const_mul,integral_const_mul,integral_const_mul,he₁,he₂,e,e,hs j i]
    ring
  have hb := integral_gram_psd r hr
  simp_rw [he] at hb
  exact hb

end Lloyd.Joint
#print axioms Lloyd.Joint.kernel_linear
