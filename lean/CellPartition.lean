import CellMoments
import Mathlib.Data.Finset.Max

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def score (a x : E) := ⟪a,x⟫ - ‖a‖^2/2
theorem margin_score (a b x : E) : margin a b x = score a x - score b x := by
  rw [margin,inner_sub_left,score,score]
  ring

variable [Fintype ι] [Nonempty ι] {A : ι → E}

theorem exists_win (A : ι → E) (x : E) : ∃ i, x ∈ win A i 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => score (A i) x) Finset.univ_nonempty
  refine ⟨i,fun k _ => ?_⟩
  rw [add_zero,margin_score,sub_nonneg]
  exact hi k (Finset.mem_univ _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem margin_ae {a b : E} (h : a ≠ b) (t : ℝ) :
    ∀ᵐ x ∂volume, margin a b x + t ≠ 0 := by
  let L : E →L[ℝ] ℝ := innerSL ℝ (a-b)
  have hL : L ≠ 0 := by
    intro he
    have h₀ := congrArg (fun f : E →L[ℝ] ℝ => f (a-b)) he
    exact (real_inner_self_pos.mpr (sub_ne_zero.mpr h)).ne' h₀
  rw [ae_iff]
  apply measure_mono_null _ (flat_null L hL (offset a b - t))
  intro x hx
  have h₁ := not_not.mp hx
  change ⟪a-b,x⟫ = (‖a‖^2 - ‖b‖^2)/2 - t
  unfold margin at h₁
  linarith only [h₁]

theorem win_unique (ha : Function.Injective A) : ∀ᵐ x ∂volume, ∃! i, x ∈ win A i 0 := by
  have ht : ∀ᵐ x ∂volume, ∀ i j, i ≠ j → margin (A i) (A j) x + 0 ≠ 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun h =>
      margin_ae (ha.ne h) 0
  filter_upwards [ht] with x hx
  obtain ⟨i,hi⟩ := exists_win A x
  refine ⟨i,hi,fun j hj => ?_⟩
  by_contra hne
  change j ≠ i at hne
  have h₁ := hi j hne.symm
  have h₂ := hj i hne
  apply hx i j hne.symm
  rw [margin_score] at h₁ h₂ ⊢
  linarith

theorem cell_sum (ha : Function.Injective A) {f : E → ℝ} (hf : Integrable f) :
    ∑ i, (∫ x in win A i 0, f x) = ∫ x, f x := by
  classical
  have hmi (i : ι) := (win_closed A i 0).measurableSet
  simp_rw [← integral_indicator (hmi _)]
  rw [← integral_finsetSum _ (fun i _ => hf.indicator (hmi i))]
  apply integral_congr_ae
  filter_upwards [win_unique ha] with x hx
  obtain ⟨i,hi,hu⟩ := hx
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact indicator_of_mem hi f
  intro j _ hne
  exact indicator_of_notMem (fun h => hne (hu j h)) f

theorem total_mass (ha : Function.Injective A) : ∑ i, cellMass A i = 1 := by
  unfold cellMass probG amount
  rw [← Finset.sum_div,cell_sum ha kernel_int]
  have h : (∫ x : E, kernel x) = normalizer E := by rw [normalizer,amount,setIntegral_univ]
  rw [h,div_self (normalizer_pos E).ne']

theorem weighted_center (ha : Function.Injective A) (hc : Centroidal A) :
    ∑ i, cellMass A i • A i = 0 := by
  suffices h : ∀ u : E, ⟪u,∑ i, cellMass A i • A i⟫ = 0 from inner_self_eq_zero.mp (h _)
  intro u
  have he := cell_sum ha (kernel_inner_int u)
  rw [kernel_inner_zero] at he
  simp_rw [hc _ u] at he
  rw [inner_sum]
  simp only [real_inner_smul_right,cellMass,probG,div_mul_eq_mul_div]
  rw [← Finset.sum_div,he,zero_div]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.total_mass
#print axioms Lloyd.Geometry.weighted_center
