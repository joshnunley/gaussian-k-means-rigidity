import GaussianObjective
import OffsetDerivative
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [Nonempty ι] {A : ι → E} {i j : ι}


theorem award_sum (ha : Function.Injective A) (z : ι → ℝ) {f : E → ℝ} (hf : Integrable f) :
    ∑ i, (∫ x in award A z i, f x) = ∫ x, f x := by
  classical
  have hmi (i : ι) : MeasurableSet (award A z i) := (zone_closed ..).measurableSet
  simp_rw [← integral_indicator (hmi _)]
  rw [← integral_finsetSum _ (fun i _ => hf.indicator (hmi i))]
  apply integral_congr_ae
  filter_upwards [award_unique ha z] with x hx
  obtain ⟨i,hi,hu⟩ := hx
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact indicator_of_mem hi f
  intro j _ hne
  exact indicator_of_notMem (fun h => hne (hu j h)) f

theorem revenue_support (ha : Function.Injective A) (z w : ι → ℝ) :
    ∑ i, offsetMass A z i * (w i-z i) ≤ revenue A w - revenue A z := by
  have he (i : ι) : offsetMass A z i * (w i-z i) =
      (∫ x in award A z i, kernel x*(w i-z i)) / normalizer E := by
    rw [integral_mul_const,offsetMass,probG,amount,div_mul_eq_mul_div]
    rfl
  simp_rw [he]
  rw [revenue,revenue,expectG,expectG,← sub_div,← Finset.sum_div,
    ← integral_sub (top_int ..) (top_int ..),← award_sum ha z ((top_int A w).sub (top_int A z) : Integrable (fun x => kernel x * topScore A w x - kernel x * topScore A z x))]
  apply div_le_div_of_nonneg_right _ (normalizer_pos _).le
  refine Finset.sum_le_sum fun i _ => ?_
  refine setIntegral_mono_on (kernel_int.mul_const _).integrableOn
    ((top_int A w).sub (top_int A z)).integrableOn (zone_closed ..).measurableSet ?_
  intro x hx
  simp only [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (kernel_pos _).le
  linarith only [le_top A w x i,(award_iff A z i x).mp hx]

theorem base_support (ha : Function.Injective A) (w : ι → ℝ) :
    ∑ i, cellMass A i * w i ≤ revenue A w - gain A := by
  simpa only [offset_zero,Pi.zero_apply,sub_zero,gain] using revenue_support ha 0 w

/-- Lower bound from reusing the original cells with arbitrary new sites. -/
theorem fixed_cells (ha : Function.Injective A) (C : ι → E) :
    ∑ i, (∫ x in win A i 0, kernel x * score (C i) x) / normalizer E ≤ gain C := by
  rw [← Finset.sum_div,gain,revenue,expectG,← cell_sum ha (top_int C 0)]
  apply div_le_div_of_nonneg_right _ (normalizer_pos _).le
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : Integrable (fun x => kernel x * score (C i) x) := by
    simpa only [add_zero] using score_int (C i) 0
  exact setIntegral_mono_on hi.integrableOn (top_int ..).integrableOn
    (win_closed ..).measurableSet fun x _ => mul_le_mul_of_nonneg_left (le_top_zero C x i)
      (kernel_pos x).le

theorem fixed_tight (ha : Function.Injective A) :
    ∑ i, (∫ x in win A i 0, kernel x * score (A i) x) / normalizer E = gain A := by
  rw [← Finset.sum_div,gain,revenue,expectG,← cell_sum ha (top_int A 0)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (win_closed ..).measurableSet ?_
  intro x hx
  simp only [top_win hx]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.revenue_support
#print axioms Lloyd.Geometry.fixed_cells
