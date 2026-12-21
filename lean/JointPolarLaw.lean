import JointWedge
import JointGaussianPair
import JointRegion

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem phase_measurable : Measurable phase := by
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

theorem diff_measurable : Measurable (fun p : ℝ × ℝ => diffSign p.1 p.2) := by
  unfold diffSign
  exact (measurable_const.sub ((phase_measurable.comp measurable_fst).mul
    (phase_measurable.comp measurable_snd))).div_const _

def disagreement (x y : E) :=
  ∫ z, diffSign ⟪x,z⟫ ⟪y,z⟫ ∂stdGaussian E

theorem diff_integrable (x y : E) :
    Integrable (fun z => diffSign ⟪x,z⟫ ⟪y,z⟫) (stdGaussian E) := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (diff_measurable.comp (pairProj x y).measurable).aestronglyMeasurable
  filter_upwards with z
  rcases diffSign_eq ⟪x,z⟫ ⟪y,z⟫ with h|h <;> simp [h]

theorem disagreement_map (x y : E) :
    disagreement x y =
      ∫ p : ℝ × ℝ, diffSign p.1 p.2 ∂(stdGaussian E).map (pairProj x y) :=
  (integral_map (pairProj x y).measurable.aemeasurable diff_measurable.aestronglyMeasurable).symm

theorem disagreement_congr {x y : E} {v w : F} (hx : ‖x‖ = ‖v‖) (hy : ‖y‖ = ‖w‖)
    (hc : ⟪x,y⟫ = ⟪v,w⟫) : disagreement x y = disagreement v w := by
  rw [disagreement_map,disagreement_map,pair_law hx hy hc]

def ray (θ : ℝ) : Space 2 :=
  cos θ • EuclideanSpace.single (0 : Fin 2) (1:ℝ) +
  sin θ • EuclideanSpace.single (1 : Fin 2) (1:ℝ)

theorem ray_inner (θ : ℝ) (x : Space 2) :
    ⟪ray θ,x⟫ = rotateCoord (x 0) (x 1) θ := by
  simp [ray,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left,rotateCoord]

theorem ray_pair (θ φ : ℝ) : ⟪ray θ,ray φ⟫ = cos (θ-φ) := by
  rw [ray_inner]
  simp [rotateCoord,ray,cos_sub]

theorem ray_norm (θ : ℝ) : ‖ray θ‖ = 1 := by
  have h := ray_pair θ θ
  rw [real_inner_self_eq_norm_sq,sub_self,cos_zero] at h
  nlinarith [norm_nonneg (ray θ)]

theorem ray_law : HalfTurn (fun x => disagreement (ray 0) (ray x)) := by
  constructor
  · intro x
    apply integral_nonneg
    intro z
    rcases diffSign_eq ⟪ray 0,z⟫ ⟪ray x,z⟫ with h|h <;> simp [h]
  · have he := projection_ne_zero (ray_norm 0)
    have h : disagreement (ray 0) (ray π) =
        ∫ _ : Space 2, (1:ℝ) ∂stdGaussian (Space 2) := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [ray_inner,rotate_zero] at hz
      rw [ray_inner,ray_inner,rotate_zero,rotate_pi,diffSign_neg hz]
    simpa using h
  intro x y hx hy hxy
  have h : disagreement (ray 0) (ray y) = disagreement (ray x) (ray (x+y)) := by
    apply disagreement_congr <;> simp [ray_norm,ray_pair]
  rw [h]
  unfold disagreement
  rw [← integral_add (diff_integrable _ _) (diff_integrable _ _)]
  apply integral_congr_ae
  filter_upwards [projection_ne_zero (ray_norm 0)] with z hz
  simp only [ray_inner,rotate_zero] at hz ⊢
  exact angle_sum hx hy hxy hz (z 1)

theorem disagreement_exact {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    disagreement x y = arccos ⟪x,y⟫ / π := by
  have h := abs_real_inner_le_norm x y
  rw [hx,hy,mul_one] at h
  have hxy := abs_le.mp h
  have he : ⟪x,y⟫ = ⟪ray 0,ray (arccos ⟪x,y⟫)⟫ := by
    rw [ray_pair,zero_sub,cos_neg,cos_arccos hxy.1 hxy.2]
  rw [disagreement_congr (hx.trans (ray_norm 0).symm)
    (hy.trans (ray_norm _).symm) he]
  exact ray_law.value (arccos_nonneg _) (arccos_le_pi _)

theorem phase_integrable (x y : E) :
    Integrable (fun z => phase ⟪x,z⟫ * phase ⟪y,z⟫) (stdGaussian E) := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact ((phase_measurable.comp (innerSL ℝ x).measurable).mul
      (phase_measurable.comp (innerSL ℝ y).measurable)).aestronglyMeasurable
  filter_upwards with z
  simp only [Real.norm_eq_abs,abs_mul,abs_phase,mul_one,le_refl]

theorem gaussian_sign_kernel {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (∫ z, phase ⟪x,z⟫ * phase ⟪y,z⟫ ∂stdGaussian E) = K ⟪x,y⟫ := by
  have h := disagreement_exact hx hy
  unfold disagreement diffSign at h
  rw [integral_div,integral_sub (integrable_const _) (phase_integrable x y),
    integral_const,probReal_univ,one_smul,arccos] at h
  unfold K scaleK
  have hp := pi_pos
  field_simp at h ⊢
  linarith only [h]

end Lloyd.Joint
#print axioms Lloyd.Joint.disagreement_exact
#print axioms Lloyd.Joint.gaussian_sign_kernel
