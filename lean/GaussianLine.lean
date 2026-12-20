import Inverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

open Set Filter Topology MeasureTheory
noncomputable section
namespace Lloyd.Gauss
/-- One-dimensional transport of strictly positive continuous weights.
The integrals need not be normalized. -/
structure Line (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x, 0 < f x
  int : Integrable f

def mass (f : ℝ → ℝ) := ∫ x, f x
def tail (f : ℝ → ℝ) (x : ℝ) := ∫ y in Ioi x, f y

namespace Line
variable {f g h : ℝ → ℝ} (F : Line f)
include F

theorem deriv (x : ℝ) : HasDerivAt (tail f) (-f x) x := by
  have hd := intervalIntegral.integral_hasDerivAt_right (a:=x) (b:=x)
    IntervalIntegrable.refl (F.cont.stronglyMeasurableAtFilter volume (𝓝 x))
    F.cont.continuousAt
  apply (hd.const_sub (tail f x)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t =>
    eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi
      F.int.integrableOn F.int.integrableOn)

omit F in
theorem hi : Tendsto (tail f) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

theorem lo : Tendsto (tail f) atBot (𝓝 (mass f)) := by
  have hu := Tendsto.const_sub (mass f)
    (tendsto_integral_Iic_zero (f:=f) (μ:=volume) (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot))
  rw [sub_zero] at hu
  apply hu.congr'
  filter_upwards with t
  change mass f - (∫ y in Iic t, f y) = tail f t
  have he := integral_add_compl (measurableSet_Iic (a:=t)) F.int
  rw [compl_Iic] at he
  exact sub_eq_of_eq_add' he.symm

theorem anti : StrictAnti (tail f) := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(F.deriv x).deriv]
  exact neg_neg_of_pos (F.pos x)

theorem total : 0 < mass f :=
  integral_pos_of_integrable_nonneg_nonzero F.cont F.int
    (fun x => (F.pos x).le) (F.pos 0).ne'

theorem interior (x : ℝ) : 0 < tail f x ∧ tail f x < mass f := by
  refine ⟨lt_of_le_of_lt ?_ (F.anti (show x < x+1 by linarith)),
    lt_of_lt_of_le (F.anti (show x-1 < x by linarith)) ?_⟩
  · apply le_of_tendsto (hi (f:=f))
    filter_upwards [eventually_ge_atTop (x+1)] with y hy
    exact F.anti.antitone hy
  apply ge_of_tendsto F.lo
  filter_upwards [eventually_le_atBot (x-1)] with y hy
  exact F.anti.antitone hy

theorem quantile {u : ℝ} (h : 0 < u) (h' : u < mass f) : ∃ x, tail f x = u := by
  obtain ⟨x,hx⟩ := ((hi (f:=f)).eventually (gt_mem_nhds h)).exists
  obtain ⟨y,hy⟩ := (F.lo.eventually (lt_mem_nhds h')).exists
  exact intermediate_value_univ x y (continuous_iff_continuousAt.mpr
    fun t => (F.deriv t).continuousAt) ⟨le_of_lt hx,le_of_lt hy⟩

theorem transport (G : Line g) {b : ℝ} (hb : 0 < b) (he : b*mass f = mass g) :
    ∃ y : ℝ → ℝ, ∀ x, HasDerivAt y (b*f x/g (y x)) x := by
  have hh (x : ℝ) : ∃ u, tail g u = b*tail f x :=
    G.quantile (mul_pos hb (F.interior x).1)
      (he ▸ mul_lt_mul_of_pos_left (F.interior x).2 hb)
  choose y hy using hh
  refine ⟨y,fun x => ?_⟩
  have d := (F.deriv x).const_mul b
  have hc : ContinuousAt y x := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have ha' := G.anti ha
      rw [hy] at ha'
      filter_upwards [d.continuousAt.eventually (gt_mem_nhds ha')] with t ht
      exact G.anti.lt_iff_gt.mp (by rw [hy]; exact ht)
    intro a ha
    have ha' := G.anti ha
    rw [hy] at ha'
    filter_upwards [d.continuousAt.eventually (lt_mem_nhds ha')] with t ht
    exact G.anti.lt_iff_gt.mp (by rw [hy]; exact ht)
  have h := HasDerivAt.of_comp_left hc (G.deriv _) d (neg_ne_zero.mpr (G.pos _).ne')
    (Eventually.of_forall hy)
  simpa only [mul_neg,neg_div_neg_eq] using h

end Line
end Lloyd.Gauss
#print axioms Lloyd.Gauss.Line.transport
