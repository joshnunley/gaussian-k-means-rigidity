import IntegratedChange
import IntegralTruncation
import FaceAction
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable [Fintype ι] [DecidableEq ι]

theorem tests_of_form {B : ι → ι → ℝ} (hs : ∀ i j, B j i = B i j)
    (hf : ∀ h : ι → ℝ, 0 ≤ ∑ i, (∑ j, B i j*h j)*h i) : TwoSite B := by
  intro i j x y
  let h (k : ι) := (if i=k then x else 0) + if j=k then y else 0
  have he (z : ι → ℝ) : ∑ k, z k * h k = z i*x + z j*y := by
    simp [h,mul_add,Finset.sum_add_distrib]
  have ht := hf h
  rw [he,he,he,hs i j] at ht
  linarith only [ht]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {A : ι → E} {u : E}

theorem face_symm (ha : Function.Injective A) (i j : ι) :
    faceMatrix A j i = faceMatrix A i j := by
  by_cases h : i=j
  · rw [h]
  rw [faceMatrix,faceMatrix,if_neg h,if_neg (Ne.symm h),tie_flip (ha.ne h)]

variable [Nonempty ι]

theorem factor_strict (ha : Function.Injective A) (hs : Spare A u)
    (h : ι → ℝ) (n : ℕ) {b : ℝ} (hb : b < gridCount n * energy A h) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), normalMass*b < ∫ y, weightedChange A h n t y := by
  let g (y : ℝ) := y^2 * bell y * (gridCount n * energy A h)
  have hg : Integrable g := bell_second_int.mul_const _
  have hl (y : ℝ) : Tendsto (fun t => min (weightedChange A h n t y) (g y))
      (𝓝[≠] 0) (𝓝 (g y)) := by
    have he : g y = bell y * (gridCount n * energy A (y • h)) := by
      rw [energy_scale]; unfold g; ring
    simp_rw [he,weightedChange,← mul_min_of_nonneg _ _ (bell_pos y).le]
    exact (clipped_limit ha (y • h) (penalty h) n).const_mul _
  apply through_min_strict (change_int hs h n)
    (fun _ ht y => mul_nonneg (bell_pos y).le (excess_nonneg ha _ _ _ ht)) hg hl
  unfold g
  rw [integral_mul_const,bell_second]
  exact mul_lt_mul_of_pos_left hb normalMass_pos

theorem factor_bound (ha : Function.Injective A) (hm : IsLocalMax gain A) (hs : Spare A u)
    (h : ι → ℝ) (n : ℕ) :
    gridCount n * energy A h ≤ -(n:ℝ)^2 * meanBid A (penalty h) := by
  by_contra! hh
  obtain ⟨t,h₁,h₂⟩ := ((factor_strict ha hs h n hh).and (change_local hm hs h n)).exists
  linarith only [h₁,h₂]

omit [Nonempty ι] in
theorem face_form (A : ι → E) (h : ι → ℝ) :
    ∑ i, (∑ j, faceMatrix A i j*h j)*h i = -2*meanBid A (penalty h)-energy A h := by
  rw [meanBid,energy,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [face_action,penalty]
  ring

theorem spare_form (ha : Function.Injective A) (hm : IsLocalMax gain A) (hs : Spare A u)
    (h : ι → ℝ) : 0 ≤ ∑ i, (∑ j, faceMatrix A i j*h j)*h i := by
  have he := pass_grid (factor_bound ha hm hs h)
  rw [face_form,sub_nonneg]
  exact he

theorem spare_tests (ha : Function.Injective A) (hm : IsLocalMax gain A) (hs : Spare A u) :
    TwoSite (faceMatrix A) :=
  tests_of_form (face_symm ha) (spare_form ha hm hs)

end Lloyd.Geometry
#print axioms Lloyd.Geometry.spare_tests
