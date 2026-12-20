import WinCells
import Mathlib.Analysis.Calculus.ParametricIntegral

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [InnerProductSpace ℝ E] in
theorem kernel_pos (x : E) : 0 < kernel x := Real.exp_pos _

omit [InnerProductSpace ℝ E] in
theorem kernel_cont : Continuous (kernel : E → ℝ) := by unfold kernel; fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem kernel_total : (∫ x : E, kernel x) = normalizer E := by
  rw [normalizer,amount,setIntegral_univ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem kernel_bound {f : E → ℝ} {K : ℝ} (h : ∀ x, |f x| ≤ K) (x : E) :
    ‖kernel x * f x‖ ≤ kernel x * K := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (kernel_pos x)]
  exact mul_le_mul_of_nonneg_left (h x) (kernel_pos x).le

theorem expect_int {f : E → ℝ} {K : ℝ} (hc : Measurable f) (h : ∀ x, |f x| ≤ K) :
    Integrable (fun x => kernel x * f x) :=
  (kernel_int.mul_const K).mono' (kernel_cont.measurable.mul hc).aestronglyMeasurable
    (Eventually.of_forall (kernel_bound h))

theorem expect_bound {f : E → ℝ} {K : ℝ} (h : ∀ x, |f x| ≤ K) :
    |expectG f| ≤ K := by
  rw [expectG,abs_div,abs_of_pos (normalizer_pos _),div_le_iff₀ (normalizer_pos _)]
  have hi := norm_integral_le_of_norm_le (kernel_int.mul_const K)
    (Eventually.of_forall (kernel_bound h))
  rw [integral_mul_const,kernel_total,Real.norm_eq_abs,mul_comm] at hi
  exact hi

theorem expect_pos {f : E → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) (hb : ∀ x, f x ≤ 1) :
    0 < expectG f := by
  have hi := expect_int hc.measurable (fun x => (abs_of_pos (hp x)).trans_le (hb x))
  exact div_pos (integral_pos_of_integrable_nonneg_nonzero (kernel_cont.mul hc) hi
    (fun x => (mul_pos (kernel_pos x) (hp x)).le) (mul_pos (kernel_pos 0) (hp 0)).ne') (normalizer_pos _)

theorem expect_limit {α : Type*} {L : Filter α} [L.IsCountablyGenerated]
    {F : α → E → ℝ} {f : E → ℝ} {K : ℝ} (hm : ∀ t, Measurable (F t))
    (hb : ∀ t x, |F t x| ≤ K)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun t => F t x) L (𝓝 (f x))) :
    Tendsto (fun t => expectG (F t)) L (𝓝 (expectG f)) := by
  apply Tendsto.div_const
  exact tendsto_integral_filter_of_dominated_convergence (fun x : E => kernel x*K)
    (Eventually.of_forall fun t => (kernel_cont.measurable.mul (hm t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (kernel_bound (hb t)))
    (kernel_int.mul_const K) (ht.mono fun x hx => hx.const_mul (kernel x))

theorem expect_cont {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {F : α → E → ℝ} {K : ℝ} (hc : Continuous (Function.uncurry F))
    (hb : ∀ t x, |F t x| ≤ K) : Continuous (fun t => expectG (F t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact expect_limit (fun v => (hc.comp (continuous_const (y:=v) |>.prodMk continuous_id)).measurable)
    hb (Eventually.of_forall fun x =>
      (hc.comp (continuous_id.prodMk (continuous_const (y:=x)))).continuousAt)

theorem expect_deriv {F G : ℝ → E → ℝ} {K R : ℝ}
    (hc : ∀ t, Continuous (F t)) (hg : ∀ t, Continuous (G t))
    (hb : ∀ t x, |F t x| ≤ K) (hd : ∀ t x, |G t x| ≤ R)
    (h : ∀ t x, HasDerivAt (fun v => F v x) (G t x) t) (t : ℝ) :
    HasDerivAt (fun v => expectG (F v)) (expectG (G t)) t := by
  have hm := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (x₀:=t) (bound:=fun x : E => kernel x*R)
    (F:=fun v x => kernel x * F v x) (F':=fun v x => kernel x * G v x)
    (univ_mem) (Eventually.of_forall fun v => (kernel_cont.mul (hc v)).aestronglyMeasurable)
    (expect_int (hc t).measurable (hb t)) (kernel_cont.mul (hg t)).aestronglyMeasurable
    (Eventually.of_forall fun x v _ => kernel_bound (hd v) x)
    (kernel_int.mul_const R) (Eventually.of_forall fun x v _ => (h v x).const_mul (kernel x))
  exact hm.2.div_const _

end Lloyd.Geometry
#print axioms Lloyd.Geometry.expect_deriv
#print axioms Lloyd.Geometry.expect_limit
