import JointTower
import JointFactor
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {f g : Ω → ℝ} {u v : Λ → ℝ} {x y q x' y' q' : ℝ}
variable {ι : Type} [Fintype ι]

omit [IsProbabilityMeasure μ] in
theorem integral_gram_psd (a : ι → Ω → ℝ)
    (hi : ∀ i j, Integrable (fun z => a i z * a j z) μ) :
    PSD (fun i j => ∫ z, a i z * a j z ∂μ) := by
  intro c
  let F := fun i j z => (c i * c j) * (a i z * a j z)
  have h (i j : ι) : Integrable (F i j) μ := (hi i j).const_mul _
  have he (i j : ι) : c i * c j * (∫ z, a i z * a j z ∂μ) = ∫ z, F i j z ∂μ :=
    (integral_const_mul _ _).symm
  simp only [bil,he]
  have hj (i : ι) : Integrable (fun z => ∑ j, F i j z) μ :=
    integrable_finsetSum _ (fun j _ => h i j)
  have hx (i : ι) : (∑ j, ∫ z, F i j z ∂μ) = ∫ z, ∑ j, F i j z ∂μ :=
    (integral_finsetSum _ (fun j _ => h i j)).symm
  simp_rw [hx]
  rw [←integral_finsetSum _ (fun i _ => hj i)]
  apply integral_nonneg
  intro z
  have hr : (∑ i, ∑ j, F i j z) = (∑ i, c i*a i z)^2 := by
    rw [sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold F;ring
  exact (sq_nonneg _).trans_eq hr.symm

def advance (x x' f u : ℝ) := forecast (1-(x+x')) (f+u) - forecast (1-x) f

theorem advance_prod_integrable (hx : Measurable f) (hy : Measurable g)
    (hx' : Measurable u) (hy' : Measurable v) (x y x' y' : ℝ) :
    Integrable (fun z => advance x x' (f z.1) (u z.2) * advance y y' (g z.1) (v z.2))
      (μ.prod ν) := by
  have hf : Measurable (fun z : Ω × Λ => f z.1) := hx.comp measurable_fst
  have hg : Measurable (fun z : Ω × Λ => g z.1) := hy.comp measurable_fst
  have hu : Measurable (fun z : Ω × Λ => f z.1 + u z.2) := hf.add (hx'.comp measurable_snd)
  have hv : Measurable (fun z : Ω × Λ => g z.1 + v z.2) := hg.add (hy'.comp measurable_snd)
  have h₁ := forecast_prod_integrable (μ := μ.prod ν) hu hv (1-(x+x')) (1-(y+y'))
  have h₂ := forecast_prod_integrable (μ := μ.prod ν) hu hg (1-(x+x')) (1-y)
  have h₃ := forecast_prod_integrable (μ := μ.prod ν) hf hv (1-x) (1-(y+y'))
  have h₄ := forecast_prod_integrable (μ := μ.prod ν) hf hg (1-x) (1-y)
  simp only [advance,sub_mul,mul_sub]
  exact (h₁.sub h₃).sub (h₂.sub h₄)

end Lloyd.Joint
#print axioms Lloyd.Joint.integral_gram_psd
