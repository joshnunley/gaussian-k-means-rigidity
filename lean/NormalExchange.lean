import TieContent
import Mathlib.LinearAlgebra.Determinant

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exchange the component along a unit normal with a new coordinate. -/
def exchange (n : E) : E × ℝ →ₗ[ℝ] E × ℝ where
  toFun p := (p.1 + (p.2 - ⟪n,p.1⟫) • n, ⟪n,p.1⟫)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,inner_add_right,Prod.mk_add_mk]
    rw [add_sub_add_comm,add_smul,add_add_add_comm]
  map_smul' t x := by
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,RingHom.id_apply,
      smul_eq_mul,← mul_sub]
    rw [mul_smul,Prod.smul_mk,smul_add,smul_eq_mul]

theorem exch_twice {n : E} (hn : ‖n‖ = 1) : Function.Involutive (exchange n) := by
  rintro ⟨x,t⟩
  have he : ⟪n,x+(t-⟪n,x⟫) • n⟫ = t := by
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    ring
  change (x+(t-⟪n,x⟫) • n+(⟪n,x⟫-⟪n,x+(t-⟪n,x⟫) • n⟫) • n,
    ⟪n,x+(t-⟪n,x⟫) • n⟫) = (x,t)
  rw [he,← neg_sub t,neg_smul,add_neg_cancel_right]

theorem exch_kernel {n : E} (hn : ‖n‖ = 1) (p : E × ℝ) :
    kernel (exchange n p).1 * bell (exchange n p).2 = kernel p.1 * bell p.2 := by
  change kernel (p.1+(p.2-⟪n,p.1⟫) • n) * bell ⟪n,p.1⟫ = _
  unfold kernel bell
  rw [← Real.exp_add,← Real.exp_add,norm_add_sq_real,norm_smul,real_inner_smul_right,
    Real.norm_eq_abs,hn,mul_one,sq_abs,real_inner_comm p.1 n]
  congr 1
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exch_volume {n : E} (hn : ‖n‖ = 1) :
    MeasurePreserving (exchange n) (volume.prod volume) (volume.prod volume) := by
  have hm := (exchange n).continuous_of_finiteDimensional.measurable
  refine ⟨hm,Measure.ext (fun S hS => ?_)⟩
  have hi : (exchange n).comp (exchange n) = LinearMap.id := LinearMap.ext (exch_twice hn)
  have hd : (LinearMap.det (exchange n))^2 = 1 := by
    rw [sq,← LinearMap.det_comp,hi,LinearMap.det_id]
  have habs : |LinearMap.det (exchange n)| = 1 := by
    nlinarith only [abs_nonneg (LinearMap.det (exchange n)),sq_abs (LinearMap.det (exchange n)),hd]
  have hne : LinearMap.det (exchange n) ≠ 0 := by
    intro h
    rw [h,abs_zero] at habs
    exact zero_ne_one habs
  rw [Measure.map_apply hm hS,Measure.addHaar_preimage_linearMap _ hne S,
    abs_inv,habs,inv_one,ENNReal.ofReal_one,one_mul]

theorem exch_embedding {n : E} (hn : ‖n‖ = 1) :
    MeasurableEmbedding (exchange n) :=
  (LinearEquiv.ofInvolutive (exchange n) (exch_twice hn)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

/-- Disintegration with an extra scalar Gaussian. The other Gaussian
coordinate remains in the ambient space. -/
theorem exchange_integral {n : E} (hn : ‖n‖ = 1) {f : E → ℝ}
    (hi : Integrable (fun x => kernel x * f x)) :
    (∫ x, kernel x * f x) * (∫ u, bell u) =
      ∫ t, bell t * ∫ x, kernel x * f (x+(t-⟪n,x⟫) • n) := by
  let g (p : E × ℝ) := kernel p.1 * f p.1 * bell p.2
  have hg : Integrable g (volume.prod volume) := hi.mul_prod bell_int
  have he := (exch_volume hn).integral_comp (exch_embedding hn) g
  have he' := (exch_volume hn).integrable_comp_of_integrable hg
  rw [← integral_prod_mul (fun x => kernel x * f x) bell]
  change (∫ p, g p ∂volume.prod volume) = _
  rw [← he,integral_prod_symm (fun p => g (exchange n p)) he']
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [g]
  rw [mul_right_comm,exch_kernel hn]
  change kernel x * bell t * f (x+(t-⟪n,x⟫) • n) = _
  ring

end Lloyd.Geometry
#print axioms Lloyd.Geometry.exch_volume
#print axioms Lloyd.Geometry.exchange_integral
