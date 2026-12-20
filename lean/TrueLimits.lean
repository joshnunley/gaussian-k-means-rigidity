import TrueProfiles
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


theorem tail_convergence (h : A i ≠ A j) (hij : i ≠ j) (fac : ∀ r s, r ≠ s → Facet A r s)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => (smoothAxis h (N n)).D.tail a) atTop
      (𝓝 ((trueProfile h hij fac).tail a)) := by
  refine tendsto_integral_of_dominated_convergence
    (F:=fun n s => smoothTie A i j (N n) 0 s/s)
    (μ:=volume.restrict (Ioi a)) (fun s => planeDensity (A i) (A j) (s-0)/s)
    (fun n => ((smoothAxis h (N n)).D.integ a ha).aestronglyMeasurable)
    (profile_int (plane_int h 0) ((plane_cont ..).comp (continuous_id.sub continuous_const)) ha)
    ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp : 0 < s := ha.trans hs
    rw [Real.norm_of_nonneg (div_pos (smooth_pos h ..) hp).le]
    exact div_le_div_of_nonneg_right (smooth_le h ..) hp.le
  exact Eventually.of_forall fun s => (smooth_limit h (regular_all hij fac 0 s) hN
    tendsto_const_nhds tendsto_const_nhds).div_const s

theorem value_convergence (h : A i ≠ A j) (hij : i ≠ j) (fac : ∀ r s, r ≠ s → Facet A r s)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (a : ℝ) :
    Tendsto (fun p : ℕ × ℝ => (smoothAxis h (N p.1)).D.f p.2)
      (atTop ×ˢ 𝓝 a) (𝓝 (tie A i j 0 a)) :=
  smooth_limit h (regular_all hij fac 0 a) (hN.comp tendsto_fst) tendsto_const_nhds tendsto_snd

omit [Fintype ι] [DecidableEq ι] in
theorem path_positive (h : A i ≠ A j) {a b : ℝ} (ha : 0 < tie A i j 0 a)
    (hb : 0 < tie A j i 0 b) {z : ℝ} (hz : z ∈ ({0, 1/2, 1} : Set ℝ)) :
    0 < content A i j (z*b) ((1-z)*a) := by
  have hi := (tie_pos h).mp ha
  rw [tie_flip h] at hb
  have hj := (tie_pos h).mp hb
  rcases hz with rfl|rfl|hz
  · simpa only [zero_mul,sub_zero,one_mul] using hi
  · have hc := content_middle hi hj
    rw [zero_add,add_zero] at hc
    rw [show 1-(1/2:ℝ)=1/2 by norm_num,one_div,inv_mul_eq_div,inv_mul_eq_div]
    exact hc
  rw [mem_singleton_iff] at hz
  simpa only [hz,one_mul,sub_self,zero_mul] using hj

theorem path_convergence (h : A i ≠ A j) (hij : i ≠ j) (fac : ∀ r s, r ≠ s → Facet A r s)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {a b : ℝ} (ha : 0 < tie A i j 0 a)
    (hb : 0 < tie A j i 0 b) {z : ℝ} (hz : z ∈ ({0, 1/2, 1} : Set ℝ)) :
    Tendsto (fun p : ℕ × ℝ × ℝ => softPath A i j (N p.1) p.2.1 p.2.2 z)
      (atTop ×ˢ 𝓝 (a,b)) (𝓝 (logPath A i j a b z)) := by
  have hp := path_positive h ha hb hz
  have hs : Tendsto (fun p : ℕ × ℝ × ℝ => p.2) (atTop ×ˢ 𝓝 (a,b)) (𝓝 (a,b)) := tendsto_snd
  exact (softT_limit h (regular_all hij fac _ _) (hN.comp tendsto_fst)
    (hs.snd_nhds.const_mul z) (hs.fst_nhds.const_mul (1-z))).log hp.ne'

end Lloyd.Geometry
#print axioms Lloyd.Geometry.path_convergence
#print axioms Lloyd.Geometry.tail_convergence
