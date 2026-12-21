import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem normal_projection {x : E} (hx : ‖x‖ = 1) :
    (stdGaussian E).map (fun z => ⟪x,z⟫) = gaussianReal 0 1 := by
  change (stdGaussian E).map (InnerProductSpace.toDual ℝ E x) = _
  rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  simp [hx]

theorem projection_ne_zero {x : E} (hx : ‖x‖ = 1) :
    ∀ᵐ z ∂stdGaussian E, ⟪x,z⟫ ≠ 0 := by
  have ha := gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero
  have he : gaussianReal 0 1 ({0} : Set ℝ) = 0 := ha (measure_singleton _)
  rw [←normal_projection hx,Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at he
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact he

omit [MeasurableSpace E] [BorelSpace E] in
def pairProj (x y : E) : E →L[ℝ] ℝ × ℝ :=
  (innerSL ℝ x).prod (innerSL ℝ y)

omit [MeasurableSpace E] [BorelSpace E] in
theorem pairProj_norm (x y : E) (L : StrongDual ℝ (ℝ × ℝ)) :
    ‖L.comp (pairProj x y)‖ = ‖L (1,0) • x + L (0,1) • y‖ := by
  have he : L.comp (pairProj x y) =
      InnerProductSpace.toDual ℝ E (L (1,0) • x + L (0,1) • y) := by
    ext z
    rw [InnerProductSpace.toDual_apply_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    change L (⟪x,z⟫,⟪y,z⟫) = _
    rw [show (⟪x,z⟫,⟪y,z⟫) = ⟪x,z⟫ • ((1,0) : ℝ × ℝ) + ⟪y,z⟫ • ((0,1) : ℝ × ℝ) by
      ext <;> simp,map_add,map_smul,map_smul]
    simp only [smul_eq_mul,mul_comm]
  rw [he]
  exact (InnerProductSpace.toDual ℝ E).norm_map _

/-- Pair distributions depend only on the Gram, including degenerate pairs. -/
theorem pair_law {x y : E} {v w : F} (hx : ‖x‖ = ‖v‖) (hy : ‖y‖ = ‖w‖)
    (hc : ⟪x,y⟫ = ⟪v,w⟫) :
    (stdGaussian E).map (pairProj x y) = (stdGaussian F).map (pairProj v w) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map,charFunDual_map,charFunDual_stdGaussian,charFunDual_stdGaussian,
    pairProj_norm,pairProj_norm]
  have h (a b : ℝ) : ‖a • x+b • y‖^2 = ‖a • v+b • w‖^2 := by
    rw [norm_add_sq_real,norm_add_sq_real]
    simp only [norm_smul,real_inner_smul_left,real_inner_smul_right,hx,hy,hc]
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow,h]

end Lloyd.Joint
#print axioms Lloyd.Joint.normal_projection
#print axioms Lloyd.Joint.projection_ne_zero
#print axioms Lloyd.Joint.pair_law
