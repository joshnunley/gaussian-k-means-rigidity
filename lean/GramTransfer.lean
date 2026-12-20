import GramSymmetry
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open WithLp
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem prod_sq (x : E) (y : F) :
    ‖toLp 2 (x,y)‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply]

theorem prod_kernel (x : E) (y : F) : kernel (toLp 2 (x,y)) = kernel x * kernel y := by
  rw [kernel,prod_sq,mul_add,Real.exp_add]; rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem prod_integral {h : WithLp 2 (E × F) → ℝ} {f : E → ℝ} {g : F → ℝ}
    (he : ∀ x y, h (toLp 2 (x,y)) = f x * g y) :
    (∫ p, h p) = (∫ x, f x) * ∫ y, g y := by
  have hm := (WithLp.volume_preserving_toLp E F).integral_comp
    (MeasurableEquiv.toLp 2 (E × F)).measurableEmbedding h
  rw [← hm,← integral_prod_mul f g]
  exact integral_congr_ae (Eventually.of_forall fun p => he p.1 p.2)

theorem prod_normalizer : normalizer (WithLp 2 (E × F)) = normalizer E * normalizer F := by
  rw [← kernel_total,← kernel_total,← kernel_total]
  exact prod_integral prod_kernel

variable [Fintype ι] [Nonempty ι]

theorem prod_left (A : ι → E) (z : ι → ℝ) :
    revenue (fun i => toLp 2 (A i,(0:F))) z = revenue A z := by
  have ht (x : E) (y : F) : kernel (toLp 2 (x,y)) *
      topScore (fun i => toLp 2 (A i,(0:F))) z (toLp 2 (x,y)) =
      (kernel x * topScore A z x) * kernel y := by
    simp only [topScore,score,prod_kernel,prod_sq,WithLp.prod_inner_apply,
      inner_zero_left,add_zero,norm_zero,zero_pow (by norm_num : 2 ≠ 0)]
    ring
  rw [revenue,expectG,prod_integral (f:=fun x => kernel x * topScore A z x) (g:=kernel) ht,
    prod_normalizer,kernel_total,mul_div_mul_right _ _ (normalizer_pos F).ne']
  rfl

theorem prod_right (B : ι → F) (z : ι → ℝ) :
    revenue (fun i => toLp 2 ((0:E),B i)) z = revenue B z := by
  have ht (x : E) (y : F) : kernel (toLp 2 (x,y)) *
      topScore (fun i => toLp 2 ((0:E),B i)) z (toLp 2 (x,y)) =
      kernel x * (kernel y * topScore B z y) := by
    simp only [topScore,score,prod_kernel,prod_sq,WithLp.prod_inner_apply,
      inner_zero_left,zero_add,norm_zero,zero_pow (by norm_num : 2 ≠ 0)]
    ring
  rw [revenue,expectG,prod_integral (f:=kernel) (g:=fun x => kernel x * topScore B z x) ht,
    prod_normalizer,kernel_total,mul_div_mul_left _ _ (normalizer_pos E).ne']
  rfl

theorem revenue_transfer {A : ι → E} {B : ι → F} (hg : ∀ i j, ⟪A i,A j⟫ = ⟪B i,B j⟫)
    (z : ι → ℝ) : revenue A z = revenue B z := by
  rw [← prod_left (F:=F),← prod_right (E:=E) B]
  refine gram_revenue ?_ z
  intro i j
  simp only [WithLp.prod_inner_apply,inner_zero_left,add_zero,zero_add,hg]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.revenue_transfer
