import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Set Filter Topology MeasureTheory
noncomputable section

/-!
# Inverting the singular tail

We start with a positive density at and above zero. The only global
input here is integrability of f(v)/v on every half-line bounded away
from zero. The singular endpoint, existence and differentiability of the
inverse, and both limiting directions are consequences.
-/
namespace Lloyd.Face

def upper (h : ℝ → ℝ) (s : ℝ) := ∫ v in Ioi s, h v

/-- The derivative of a one-sided improper integral comes from a local
interval. No integrability at the singular endpoint is required. -/
theorem upper_deriv {h : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hc : ContinuousOn h (Ioi 0))
    (hi : ∀ a : ℝ, 0 < a → IntegrableOn h (Ioi a)) :
    HasDerivAt (upper h) (-h s) s := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (a := s) (b := s) IntervalIntegrable.refl
    (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (hc.continuousAt (Ioi_mem_nhds hs))
  apply (hd.const_sub (upper h s)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi (hi s hs) (hi t ht))

theorem upper_cont_zero {h : ℝ → ℝ} (hc : Continuous h) (hi : IntegrableOn h (Ioi 0)) :
    Tendsto (upper h) (𝓝[>] 0) (𝓝 (upper h 0)) := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (a := (0:ℝ)) (b := 0) IntervalIntegrable.refl
    (hc.stronglyMeasurableAtFilter volume (𝓝 0)) (hc.continuousAt)
  have ht := (hd.const_sub (upper h 0)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simp only [intervalIntegral.integral_same, sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Ioi (0:ℝ))
  exact (eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi (le_of_lt ht))))).symm

/-- Limiting densities may stop at a finite endpoint. -/
structure Profile where
  f : ℝ → ℝ
  pos0 : 0 < f 0
  nonneg : ∀ s, 0 ≤ s → 0 ≤ f s
  initial : ∀ a b, 0 < a → a < b → 0 < f b → 0 < f a
  cont : Continuous f
  integ : ∀ a : ℝ, 0 < a → IntegrableOn (fun s => f s / s) (Ioi a)

structure Density extends Profile where
  pos : ∀ s, 0 ≤ s → 0 < f s

namespace Profile
variable (D : Profile)

def tail := upper (fun s => D.f s / s)

theorem tail_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt D.tail (-(D.f s/s)) s :=
  upper_deriv hs (D.cont.continuousOn.div continuousOn_id
    (fun _ h => (show (0:ℝ) < _ from h).ne')) D.integ

theorem tail_cont : ContinuousOn D.tail (Ioi 0) :=
  continuousOn_of_forall_continuousAt fun _ hs => (D.tail_deriv hs).continuousAt

theorem far : Tendsto D.tail atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

/-- Continuity at the origin gives a strictly positive coefficient in
the logarithmic divergence, even with no explicit modulus of continuity. -/
theorem near : Tendsto D.tail (𝓝[>] 0) atTop := by
  let c := D.f 0 / 2
  have hp : 0 < c := half_pos D.pos0
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (D.cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds
      (show c < D.f 0 from half_lt_self D.pos0)))
  let a := δ/2
  have ha : 0 < a := half_pos hδ
  let G (s : ℝ) := D.tail s + c * Real.log s
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt G (-(D.f s/s) + c*s⁻¹) s :=
    (D.tail_deriv hs).add ((Real.hasDerivAt_log hs.ne').const_mul c)
  have hg : StrictAntiOn G (Ioc 0 a) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (continuousOn_of_forall_continuousAt
      (fun s hs => (hd s hs.1).continuousAt)) ?_
    intro s hs
    have hm : s ∈ Ioc (0:ℝ) a := interior_subset hs
    have hf : c < D.f s := by
      apply hb
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hm.1]
      exact hm.2.trans_lt (half_lt_self hδ)
    rw [(hd s hm.1).deriv, ← div_eq_mul_inv]
    linarith [div_lt_div_of_pos_right hf hm.1]
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [Ioc_mem_nhdsGT ha, Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot ((G a - b)/c))] with s hs hlog
  have hl := (le_div_iff₀ hp).mp hlog
  have hm := hg.antitoneOn hs (show a ∈ Ioc (0:ℝ) a from ⟨ha,le_rfl⟩) hs.2
  change D.tail a + c * Real.log a ≤ D.tail s + c * Real.log s at hm
  unfold G at hl
  linarith

theorem solution {u : ℝ} (hu : 0 < u) : ∃ s : ℝ, 0 < s ∧ D.tail s = u := by
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and
    (D.near.eventually (eventually_ge_atTop u))).exists
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop a).and
    (D.far.eventually (gt_mem_nhds hu))).exists
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hb
    (D.tail_cont.mono (fun _ ht => lt_of_lt_of_le ha ht.1)) (show u ∈ Icc (D.tail b) (D.tail a)
      from ⟨le_of_lt hb',ha'⟩)
  exact ⟨s, lt_of_lt_of_le ha hs.1, hs'⟩

end Profile

namespace Density
variable (D : Density)

abbrev tail := D.toProfile.tail

theorem tail_anti : StrictAntiOn D.tail (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) D.toProfile.tail_cont ?_
  intro s hs
  have hp : 0 < s := interior_subset hs
  rw [(D.toProfile.tail_deriv hp).deriv]
  exact neg_neg_of_pos (div_pos (D.pos s hp.le) hp)

theorem tail_pos {s : ℝ} (hs : 0 < s) : 0 < D.tail s := by
  obtain ⟨b, hb⟩ := exists_gt s
  have hp := hs.trans hb
  refine lt_of_le_of_lt (b := D.tail b) ?_ (D.tail_anti hs hp hb)
  apply le_of_tendsto D.toProfile.far
  filter_upwards [eventually_ge_atTop b] with t ht
  exact D.tail_anti.antitoneOn hp (hp.trans_le ht) ht

open Classical in
def inverse (u : ℝ) : ℝ :=
  if hu : 0 < u then (D.toProfile.solution hu).choose else 0

theorem inv_spec {u : ℝ} (hu : 0 < u) :
    0 < D.inverse u ∧ D.tail (D.inverse u) = u := by
  rw [inverse, dif_pos hu]
  exact (D.toProfile.solution hu).choose_spec

theorem inverse_tail {s : ℝ} (hs : 0 < s) : D.inverse (D.tail s) = s :=
  D.tail_anti.injOn (D.inv_spec (D.tail_pos hs)).1 hs (D.inv_spec (D.tail_pos hs)).2

theorem below {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (h : u < D.tail s) :
    s < D.inverse u :=
  (D.tail_anti.lt_iff_gt (D.inv_spec hu).1 hs).mp (by rw [(D.inv_spec hu).2]; exact h)

theorem above {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (h : D.tail s < u) :
    D.inverse u < s :=
  (D.tail_anti.lt_iff_gt hs (D.inv_spec hu).1).mp (by rw [(D.inv_spec hu).2]; exact h)

/-- Pointwise convergence of the tails at positive arguments suffices
for joint convergence of the inverses in both the data and the level.
The limiting density is allowed to have a finite support endpoint. -/
theorem bracket {α : Type*} {L : Filter α} (D' : α → Density) (v : α → ℝ)
    (T : ℝ → ℝ) {u x : ℝ} (hu : 0 < u) (hx : 0 < x)
    (hv : Tendsto v L (𝓝 u))
    (ht : ∀ s, 0 < s → Tendsto (fun p => (D' p).tail s) L (𝓝 (T s)))
    (ha : ∀ s, 0 < s → s < x → u < T s)
    (hb : ∀ s, x < s → T s < u) :
    Tendsto (fun p => (D' p).inverse (v p)) L (𝓝 x) := by
  have lt_eventually {f g : α → ℝ} {r s : ℝ}
      (hf : Tendsto f L (𝓝 r)) (hg : Tendsto g L (𝓝 s)) (h : r < s) :
      ∀ᶠ p in L, f p < g p := by
    obtain ⟨m,hm,hm'⟩ := exists_between h
    filter_upwards [hf.eventually (gt_mem_nhds hm),hg.eventually (lt_mem_nhds hm')]
      with p hp hp'
    exact lt_trans hp hp'
  refine tendsto_order.mpr ⟨fun a h => ?_, fun b h => ?_⟩
  · obtain ⟨s,hs,hs'⟩ := exists_between (max_lt h hx)
    obtain ⟨has,hps⟩ := max_lt_iff.mp hs
    filter_upwards [hv.eventually (lt_mem_nhds hu),
      lt_eventually hv (ht s hps) (ha s hps hs')] with p h1 h2
    exact has.trans ((D' p).below h1 hps h2)
  · filter_upwards [hv.eventually (lt_mem_nhds hu),
      lt_eventually (ht b (hx.trans h)) hv (hb b h)] with p h1 h2
    exact (D' p).above h1 (hx.trans h) h2

theorem inv_cont {u : ℝ} (hu : 0 < u) : ContinuousAt D.inverse u := by
  obtain ⟨hx,he⟩ := D.inv_spec hu
  exact bracket (fun _ => D) id D.tail hu hx tendsto_id (fun _ _ => tendsto_const_nhds)
    (fun _ hs h => he ▸ D.tail_anti hs hx h)
    (fun _ h => he ▸ D.tail_anti hx (hx.trans h) h)

theorem inv_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt D.inverse (-D.inverse u / D.f (D.inverse u)) u := by
  have hx := (D.inv_spec hu).1
  have h := HasDerivAt.of_local_left_inverse (D.inv_cont hu) (D.toProfile.tail_deriv hx)
    (neg_ne_zero.mpr (div_pos (D.pos _ hx.le) hx).ne')
    (by filter_upwards [Ioi_mem_nhds hu] with t ht; exact (D.inv_spec ht).2)
  simpa only [inv_neg, inv_div, neg_div] using h

theorem inv_start : Tendsto D.inverse (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨b,hb⟩ := exists_gt (max a (0:ℝ))
  obtain ⟨hab,hp⟩ := max_lt_iff.mp hb
  filter_upwards [Ioo_mem_nhdsGT (D.tail_pos hp)] with u hu
  exact (hab.trans (D.below hu.1 hp hu.2)).le

theorem inv_end : Tendsto D.inverse atTop (𝓝[>] (0:ℝ)) := by
  have hp : ∀ᶠ u in atTop, 0 < D.inverse u :=
    (eventually_gt_atTop (0:ℝ)).mono fun _ hu => (D.inv_spec hu).1
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr
    ⟨fun a h => hp.mono fun _ hv => h.trans hv, fun b h => ?_⟩, hp⟩
  filter_upwards [eventually_gt_atTop (D.tail b)] with u hu
  exact D.above ((D.tail_pos h).trans hu) h hu

end Density
end Lloyd.Face

#print axioms Lloyd.Face.Profile.near
#print axioms Lloyd.Face.Density.bracket
#print axioms Lloyd.Face.Density.inv_deriv
#print axioms Lloyd.Face.Density.inv_start
#print axioms Lloyd.Face.Density.inv_end
