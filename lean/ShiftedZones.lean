import GaussianRigidity
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {A : ι → E} {i j : ι}

/-- Each rival can move its threshold independently. -/
def zone (A : ι → E) (i : ι) (z : ι → ℝ) :=
  {x | ∀ k, i ≠ k → 0 ≤ margin (A i) (A k) x + z k}

def crossSection (A : ι → E) (i j : ι) (z : ι → ℝ) (s : ℝ) :=
  {x | ∀ k : Rival i j, 0 ≤ rowSlack (A i) (A j) (A k.val) 0 s x + z k.val}

theorem zone_closed (A : ι → E) (i : ι) (z : ι → ℝ) : IsClosed (zone A i z) := by
  unfold zone
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((margin_cont ..).add continuous_const)

theorem cross_closed (A : ι → E) (i j : ι) (z : ι → ℝ) (s : ℝ) :
    IsClosed (crossSection A i j z s) := by
  unfold crossSection
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const ((row_cont ..).add continuous_const)

theorem zone_project (h : A i ≠ A j) (z : ι → ℝ) (s : ℝ) (x : E) :
    projectTie (A i) (A j) 0 s x ∈ zone A i z ↔ -z j ≤ s ∧ x ∈ crossSection A i j z s := by
  constructor
  · intro hx
    have ht := hx j (fun hij => h (congrArg _ hij))
    rw [projected_margin h,sub_zero] at ht
    refine ⟨by linarith only [ht],fun k => ?_⟩
    rw [rowSlack,add_zero]
    exact hx _ k.property.1
  intro hx k hk
  by_cases he : j=k
  · subst k
    rw [projected_margin h,sub_zero]
    linarith only [hx.1]
  simpa only [rowSlack,add_zero] using hx.2 ⟨k,hk,he⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def tilted (A : ι → E) (i j : ι) (z : ι → ℝ) (s : ℝ) :=
  planeDensity (A i) (A j) (s-0) * probG (crossSection A i j z s)

theorem zone_probability (h : A i ≠ A j) (z : ι → ℝ) :
    probG (zone A i z) = ∫ s in Ioi (-z j), tilted A i j z s := by
  have hc := (zone_closed A i z).measurableSet
  rw [← probG_indicator hc,disintegrate h 0 (event_int hc),← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : -z j ≤ s
  · rw [indicator_of_mem (mem_Ici.mpr hs),tilted,
      ← probG_indicator (cross_closed A i j z s).measurableSet]
    congr 2
    funext x
    rw [Function.comp_apply]
    by_cases hx : x ∈ crossSection A i j z s
    · rw [indicator_of_mem ((zone_project h z s x).mpr ⟨hs,hx⟩),indicator_of_mem hx]
    rw [indicator_of_notMem (fun h₀ => hx ((zone_project h z s x).mp h₀).2),indicator_of_notMem hx]
  rw [indicator_of_notMem (show s ∉ Ici (-z j) from hs)]
  have he : (zone A i z).indicator (fun _ => (1:ℝ)) ∘ projectTie (A i) (A j) 0 s =
      fun _ => 0 := by
    funext x
    rw [Function.comp_apply,indicator_of_notMem]
    exact fun hx => hs ((zone_project h _ _ _).mp hx).1
  rw [he]
  simp [expectG]

theorem tilted_bound (h : A i ≠ A j) (z : ι → ℝ) (s : ℝ) :
    ‖tilted A i j z s‖ ≤ planeDensity (A i) (A j) (s-0) := by
  rw [tilted,Real.norm_of_nonneg (mul_nonneg (plane_pos h _).le (probG_nonneg _))]
  exact mul_le_of_le_one_right (plane_pos h _).le
    ((div_le_one (normalizer_pos _)).mpr (amount_mono (subset_univ _)))

theorem tilted_sm (A : ι → E) (i j : ι) (z : ι → ℝ) :
    StronglyMeasurable (tilted A i j z) := by
  let B : Set (ℝ × E) := {p | p.2 ∈ crossSection A i j z p.1}
  have hc : IsClosed B := by
    change IsClosed {p : ℝ × E | ∀ k : Rival i j,
      0 ≤ rowSlack (A i) (A j) (A k.val) 0 p.1 p.2 + z k.val}
    rw [ofPred_forall]
    refine isClosed_iInter fun k => isClosed_le continuous_const (show Continuous
      (fun p : ℝ × E => rowSlack (A i) (A j) (A k.val) 0 p.1 p.2 + z k.val) from ?_)
    unfold rowSlack projectTie margin
    fun_prop
  have hk : Continuous (fun p : ℝ × E => kernel p.2) := kernel_cont.comp continuous_snd
  have hs := (hk.stronglyMeasurable.indicator hc.measurableSet).integral_prod_right'
    (ν:=volume)
  have he : (fun s => probG (crossSection A i j z s)) = fun s =>
      (∫ x, B.indicator (fun p => kernel p.2) (s,x)) / normalizer E := by
    funext s
    simp only [probG,amount,← integral_indicator (cross_closed A i j z s).measurableSet]
    congr 1
  apply ((plane_cont (A i) (A j)).comp (continuous_id.sub
    (continuous_const (y:=(0:ℝ))))).stronglyMeasurable.mul
  rw [he]
  simp only [div_eq_mul_inv]
  exact hs.mul stronglyMeasurable_const

theorem tilted_int (h : A i ≠ A j) (z : ι → ℝ) : Integrable (tilted A i j z) :=
  (plane_int h 0).mono' (tilted_sm ..).aestronglyMeasurable
    (Eventually.of_forall (tilted_bound h z))

end Lloyd.Geometry
#print axioms Lloyd.Geometry.zone_probability
