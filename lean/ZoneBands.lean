import ShiftedZones
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Finite ι] {A : ι → E} {i j : ι}

theorem tilted_limit {α : Type*} {L : Filter α} [L.IsCountablyGenerated]
    (ha : Function.Injective A) (hij : i ≠ j) {z : α → ι → ℝ} {s : α → ℝ}
    (hz : ∀ k, Tendsto (fun t => z t k) L (𝓝 0)) (hs : Tendsto s L (𝓝 0)) :
    Tendsto (fun t => tilted A i j (z t) (s t)) L (𝓝 (tie A i j 0 0)) := by
  refine ((plane_cont (A i) (A j)).continuousAt.tendsto.comp (hs.sub_const 0)).mul ?_
  apply Tendsto.div_const
  refine amount_limit (Eventually.of_forall fun _ => (cross_closed ..).measurableSet)
    (cylinder_closed ..).measurableSet ?_
  filter_upwards [regular_zero ha hij] with y hy
  have he : ∀ᶠ t in L, ∀ k : Rival i j,
      (0 ≤ rowSlack (A i) (A j) (A k.val) 0 (s t) y + z t k.val) ↔
      0 ≤ rowSlack (A i) (A j) (A k.val) 0 0 y := by
    rw [eventually_all]
    intro k
    have hm := (row_limit (a':=fun _ => A i) (b':=fun _ => A j) (c':=fun _ => A k.val)
      (ha.ne hij) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      (tendsto_const_nhds (x:=(0:ℝ))) hs y).add (hz k.val)
    rw [add_zero] at hm
    rcases lt_or_gt_of_ne (hy k) with h|h
    · filter_upwards [hm.eventually (gt_mem_nhds h)] with t ht
      exact iff_of_false (not_le.mpr ht) (not_le.mpr h)
    filter_upwards [hm.eventually (lt_mem_nhds h)] with t ht
    exact iff_of_true (le_of_lt ht) h.le
  exact he.mono fun _ ht => forall_congr' ht

theorem tilted_average (ha : Function.Injective A) (hij : i ≠ j) {z : ℝ → ι → ℝ}
    (hz : ∀ k, Tendsto (fun t => z t k) (𝓝 0) (𝓝 0)) (r : ℝ) :
    Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, tilted A i j (z t) (-(t*r)*x))
      (𝓝 0) (𝓝 (tie A i j 0 0)) := by
  have h := ha.ne hij
  have hp := mul_pos (length_pos h) normalMass_pos
  let M := 1/(‖A i-A j‖*normalMass)
  have hl : Tendsto (fun t : ℝ => ∫ x in Ioc (0:ℝ) 1, tilted A i j (z t) (-(t*r)*x))
      (𝓝 0) (𝓝 (∫ _x in Ioc (0:ℝ) 1, tie A i j 0 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun t =>
        ((tilted_sm ..).comp_measurable (measurable_const.mul measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_)
      (integrableOn_const (measure_Ioc_lt_top.ne)) ?_
    · exact (tilted_bound h ..).trans
        (div_le_div_of_nonneg_right (bell_le _) hp.le)
    refine Eventually.of_forall fun x => tilted_limit ha hij hz ?_
    simpa only [zero_mul,neg_zero,id_eq] using
      (((tendsto_id (x:=𝓝 (0:ℝ))).mul_const r).neg.mul_const x)
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  simpa using hl

theorem tilted_band (ha : Function.Injective A) (hij : i ≠ j) {z : ℝ → ι → ℝ}
    (hz : ∀ k, Tendsto (fun t => z t k) (𝓝 0) (𝓝 0)) (r : ℝ) :
    HasDerivAt (fun t => ∫ s in -(t*r)..0, tilted A i j (z t) s)
      (tie A i j 0 0*r) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((tilted_average ha hij hz r).mul_const r).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  have he := intervalIntegral.smul_integral_comp_mul_left (tilted A i j (z t))
    (a:=(0:ℝ)) (b:=1) (-(t*r))
  rw [smul_eq_mul,mul_zero,mul_one] at he
  rw [slope_def_field,zero_mul,neg_zero,intervalIntegral.integral_same,sub_zero,sub_zero,
    intervalIntegral.integral_symm (b:=-(t*r)),← he]
  field_simp

end Lloyd.Geometry
#print axioms Lloyd.Geometry.tilted_band
