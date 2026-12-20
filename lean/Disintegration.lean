import NormalExchange
import PlaneDensity

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem real_substitution (g : ℝ → ℝ) (b : ℝ) {l : ℝ} (hl : 0 < l) :
    (∫ t, g (l*t+b)) = l⁻¹ * ∫ x, g x := by
  have h := Measure.integral_comp_mul_left (fun x => g (x+b)) l
  rw [integral_add_right_eq_self g b,abs_of_pos (inv_pos.mpr hl),smul_eq_mul] at h
  exact h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Expectation as an integral over the signed shifted margin. Valid
for arbitrary measurable events as well as the moment identities. -/
theorem disintegrate {a b : E} (hab : a ≠ b) (v : ℝ) {f : E → ℝ}
    (hi : Integrable (fun x => kernel x * f x)) :
    expectG f = ∫ s, planeDensity a b (s-v) * expectG (f ∘ projectTie a b v s) := by
  let l := ‖a-b‖
  let n := l⁻¹ • (a-b)
  have hl : 0 < l := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hn : ‖n‖ = 1 := by
    rw [show n = l⁻¹ • (a-b) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le]
    exact inv_mul_cancel₀ hl.ne'
  let G (s : ℝ) := bell ((s-v+offset a b)/l) * ∫ x, kernel x * f (projectTie a b v s x)
  have he : (∫ x, kernel x*f x) * normalMass = l⁻¹ * ∫ s, G s := by
    rw [normalMass,exchange_integral hn hi,← real_substitution G (-offset a b+v) hl]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hc : (l*t+(-offset a b+v)-v+offset a b)/l=t :=
      (div_eq_iff hl.ne').mpr (by ring)
    dsimp only [G]
    rw [hc,show l*t+(-offset a b+v)=l*t-offset a b+v by ring]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [n,l]
    rw [plane_shift hab]
  have hr (s : ℝ) : planeDensity a b (s-v) * expectG (f ∘ projectTie a b v s) =
      G s / (l*normalMass*normalizer E) := by
    dsimp only [planeDensity,expectG,G,l,Function.comp_apply]
    rw [div_mul_div_comm]
  simp_rw [hr]
  rw [integral_div,expectG]
  have hm := normalMass_pos
  have hz := normalizer_pos E
  field_simp at he ⊢
  linarith only [he]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.disintegrate
