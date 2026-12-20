import StripComparison

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {A : ι → E} {i j : ι}

theorem content_measurable (A : ι → E) (i j : ι) :
    StronglyMeasurable (fun s => content A i j 0 s) := by
  let B : Set (ℝ × E) := {p | p.2 ∈ cylinder A i j 0 p.1}
  have hc : IsClosed B := by
    change IsClosed {p : ℝ × E | ∀ k : Rival i j,
      0 ≤ rowSlack (A i) (A j) (A k.val) 0 p.1 p.2}
    rw [ofPred_forall]
    refine isClosed_iInter fun k => isClosed_le continuous_const (show Continuous
      (fun p : ℝ × E => rowSlack (A i) (A j) (A k.val) 0 p.1 p.2) from ?_)
    unfold rowSlack projectTie margin
    fun_prop
  have hk : Continuous (fun p : ℝ × E => kernel p.2) := by unfold kernel; fun_prop
  have hs := (hk.stronglyMeasurable.indicator hc.measurableSet).integral_prod_right'
    (ν:=volume)
  have he : (fun s => content A i j 0 s) = fun s =>
      (∫ x, B.indicator (fun p => kernel p.2) (s,x)) / normalizer E := by
    funext s
    simp only [content,amount,← integral_indicator (cylinder_closed A i j 0 s).measurableSet]
    congr 1
  rw [he]
  simp only [div_eq_mul_inv]
  exact hs.mul stronglyMeasurable_const

theorem tie_integrable (hab : A i ≠ A j) : Integrable (tie A i j 0) := by
  have hi := plane_int hab 0
  have hc : StronglyMeasurable (tie A i j 0) :=
    ((plane_cont (A i) (A j)).comp (continuous_id.sub continuous_const)).stronglyMeasurable.mul
      (content_measurable A i j)
  apply hi.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun s => by
    rw [Real.norm_of_nonneg (tie_nonneg hab 0 s)]
    exact tie_le hab _ _

section
variable [Finite ι]

theorem tie_zero_cont (ha : Function.Injective A) (hij : i ≠ j) : ContinuousAt (tie A i j 0) 0 := by
  have hc : Tendsto (fun s => content A i j 0 s) (𝓝 0) (𝓝 (content A i j 0 0)) :=
    content_limit (ha.ne hij) (regular_zero ha hij)
      (A':=fun _ => A) (fun _ => tendsto_const_nhds) tendsto_const_nhds tendsto_id
  exact ((plane_cont (A i) (A j)).continuousAt.tendsto.comp
    (tendsto_id.sub_const (0:ℝ))).mul hc

theorem test_derivative (ha : Function.Injective A) (hij : i ≠ j) :
    HasDerivAt (fun v => probG (rivalTest A i j v)) (tie A i j 0 0) 0 := by
  let F := tie A i j 0
  have hi := tie_integrable (ha.ne hij)
  have hc := tie_zero_cont ha hij
  have hd := intervalIntegral.integral_hasDerivAt_right (a:=(0:ℝ)) (b:=0)
    IntervalIntegrable.refl (hi.aestronglyMeasurable.stronglyMeasurableAtFilter) hc
  have hd' : HasDerivAt (fun v => -v) (-1) (0:ℝ) := (hasDerivAt_id' _).neg
  have h := (hd.const_sub (∫ s in Ioi (0:ℝ), F s))
  have hg : HasDerivAt (fun t => ∫ s in Ioi t, F s) (-F 0) 0 := by
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall fun _ =>
      eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi
        hi.integrableOn hi.integrableOn)
  have hu := (show HasDerivAt (fun t => ∫ s in Ioi t, F s) (-F 0) (-(0:ℝ))
    by rwa [neg_zero]).comp 0 hd'
  rw [neg_mul_neg,mul_one] at hu
  exact hu.congr_of_eventuallyEq (Eventually.of_forall fun v => test_probability (ha.ne hij) v)

end
variable [Fintype ι] [DecidableEq ι]

def perimeter (A : ι → E) (i : ι) := ∑ j ∈ Finset.univ.erase i, tie A i j 0 0

theorem strip_deriv (ha : Function.Injective A) (i : ι) :
    HasDerivAt (strip A i) (perimeter A i) 0 := by
  unfold strip perimeter
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro j hj
  exact (test_derivative ha (Finset.mem_erase.mp hj).1.symm).sub_const _

theorem strip_zero (A : ι → E) (i : ι) : strip A i 0 = cellMass A i := by
  unfold strip
  rw [Finset.sum_eq_zero,add_zero]
  intro j hj
  rw [test_zero A (Finset.mem_erase.mp hj).1.symm]
  exact sub_self _

end Lloyd.Geometry
#print axioms Lloyd.Geometry.strip_deriv
