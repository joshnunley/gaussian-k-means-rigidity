import LocalCentroids
import SpareDirection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Module
open scoped InnerProductSpace
variable [Fintype ι] [DecidableEq ι] {A : ι → E}

theorem gram_affine {t : ℝ} (ht : 0 < t) (hg : simplexGram A t) :
    AffineIndependent ℝ A := by
  rw [affineIndependent_iff]
  intro S w hw hA i hi
  have hh := congrArg (fun z => ⟪z,A i⟫) hA
  unfold simplexGram at hg
  simp only [sum_inner,real_inner_smul_left,inner_zero_left,hg,mul_sub,Finset.sum_sub_distrib] at hh
  rw [← Finset.sum_mul,hw,zero_mul,sub_zero] at hh
  simp [mul_ite,hi] at hh
  exact hh.resolve_right ht.ne'

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Nonempty ι]

omit [DecidableEq ι] in
theorem spare_of_rank (ha : Function.Injective A) (hc : Centroidal A)
    (hr : finrank ℝ (vectorSpan ℝ (range A)) < finrank ℝ E) :
    ∃ u : E, Spare A u := by
  let K := vectorSpan ℝ (range A)
  have hd := K.finrank_add_finrank_orthogonal
  have hp : 0 < finrank ℝ Kᗮ := by
    change finrank ℝ K < _ at hr
    omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have hz : (v:E) ≠ 0 := fun h => hv (Subtype.ext h)
  have he (i j : ι) : ⟪A j,(v:E)⟫ = ⟪A i,(v:E)⟫ := by
    have hm : A j - A i ∈ K := vsub_mem_vectorSpan ℝ (mem_range_self j) (mem_range_self i)
    exact sub_eq_zero.mp (by rw [← inner_sub_left]; exact (K.mem_orthogonal _).mp v.property _ hm)
  refine ⟨‖(v:E)‖⁻¹ • (v:E),?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  intro i
  have h : ⟪∑ j, cellMass A j • A j,(v:E)⟫ = 0 := by rw [weighted_center ha hc,inner_zero_left]
  rw [sum_inner] at h
  have ht : ∑ j, cellMass A j*⟪A i,(v:E)⟫ = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [real_inner_smul_left,he i j]
  rw [← Finset.sum_mul,total_mass ha,one_mul] at ht
  rw [real_inner_smul_right,ht,mul_zero]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.spare_of_rank
#print axioms Lloyd.Geometry.gram_affine
