import OffsetGrid
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


def Spare (A : ι → E) (u : E) := ‖u‖ = 1 ∧ ∀ i, ⟪A i,u⟫ = 0

def pushSites (A : ι → E) (u : E) (h : ι → ℝ) (t : ℝ) (i : ι) :=
  A i + (t*h i) • u

def penalty (h : ι → ℝ) (i : ι) := -(h i)^2/2

variable {A : ι → E} {u : E}

theorem push_score (hs : Spare A u) (h : ι → ℝ) (n : ℕ) (t y : ℝ) (x : E) (i : ι) :
    score (pushSites A u h (n*t) i) (x+(y-⟪u,x⟫) • u) =
      score (A i) x + tiltedBids (y • h) (penalty h) n t i := by
  simp only [score,pushSites,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_add_sq_real,norm_smul,
    Real.norm_eq_abs,hs.1,hs.2,tiltedBids,penalty,Pi.smul_apply,smul_eq_mul,mul_pow,sq_abs]
  ring

variable [Fintype ι] [Nonempty ι]

theorem push_top (hs : Spare A u) (h : ι → ℝ) (n : ℕ) (t y : ℝ) (x : E) :
    topScore (pushSites A u h (n*t)) 0 (x+(y-⟪u,x⟫) • u) =
      topScore A (tiltedBids (y • h) (penalty h) n t) x := by
  simp only [topScore,push_score hs,Pi.zero_apply,add_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


omit [Fintype ι] [Nonempty ι] in
theorem exchange_int {f : E → ℝ} (hu : ‖u‖ = 1)
    (hi : Integrable (fun x => kernel x * f x)) :
    Integrable (fun y => bell y * ∫ x, kernel x * f (x+(y-⟪u,x⟫) • u)) := by
  let g (p : E × ℝ) := kernel p.1 * f p.1 * bell p.2
  have hg : Integrable g (volume.prod volume) := hi.mul_prod bell_int
  have he := (exch_volume hu).integrable_comp_of_integrable hg
  refine he.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply,g]
  rw [mul_right_comm,exch_kernel hu]
  change kernel x * bell y * f (x+(y-⟪u,x⟫) • u) = _
  ring

theorem push_int (hs : Spare A u) (h : ι → ℝ) (n : ℕ) (t : ℝ) :
    Integrable (fun y => bell y * revenue A (tiltedBids (y • h) (penalty h) n t)) := by
  have hi := exchange_int hs.1 (top_int (pushSites A u h (n*t)) 0)
  simp_rw [push_top hs] at hi
  simp only [revenue,expectG,← mul_div_assoc]
  exact hi.div_const _

theorem push_integral (hs : Spare A u) (h : ι → ℝ) (n : ℕ) (t : ℝ) :
    (∫ y, bell y * revenue A (tiltedBids (y • h) (penalty h) n t)) =
      gain (pushSites A u h (n*t)) * normalMass := by
  have he := exchange_integral hs.1 (top_int (pushSites A u h (n*t)) 0)
  simp_rw [push_top hs] at he
  simp only [gain,revenue,expectG,← mul_div_assoc]
  rw [integral_div,← he,div_mul_eq_mul_div,normalMass]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.push_integral
