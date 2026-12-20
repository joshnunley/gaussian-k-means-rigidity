import OffsetDerivative
import TranslatedCells
import Mathlib.LinearAlgebra.AffineSpace.Independent
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


/-- Testing translations and using the exponential tangent gives the full
cell first-moment identity without a boundary divergence theorem. -/
theorem cell_flux (ha : Function.Injective A) (i : ι) (u : E) :
    laplace A (projectSites A u) i = cellLinear A i u := by
  let B (t : ℝ) := cellMass A i * (1-t^2*‖u‖^2/2) + t*cellLinear A i u
  have hB : HasDerivAt B (cellLinear A i u) 0 := by
    have h := hasDerivAt_id' (0:ℝ)
    simpa [B,Pi.add_def] using ((((((h.pow 2).mul_const (‖u‖^2)).div_const
      2).const_sub 1).const_mul (cellMass A i)).add (h.mul_const (cellLinear A i u)))
  let F (t : ℝ) := offsetMass A (t • projectSites A u) i
  have hm : IsLocalMin (F-B) 0 := by
    refine Eventually.of_forall fun t => ?_
    have hz : F 0 - B 0 = 0 := by simp [F,B,offset_zero]
    change F 0 - B 0 ≤ F t - B t
    rw [hz,sub_nonneg]
    exact translate_bound A i u t
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero ((offset_derivative ha (projectSites A u) i).sub hB))

theorem face_action (A : ι → E) (i : ι) (z : ι → ℝ) :
    ∑ j, faceMatrix A i j*z j = cellMass A i*z i - laplace A z i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, faceMatrix A i j*z j =
      ∑ j ∈ Finset.univ.erase i, tie A i j 0 0*z j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [faceMatrix,if_neg (Finset.mem_erase.mp hj).1.symm]
  rw [he,faceMatrix,if_pos rfl,diagonal,perimeter,laplace]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

theorem face_centers (ha : Function.Injective A) (hc : Centroidal A) (i : ι) :
    ∑ j, faceMatrix A i j • A j = 0 := by
  suffices H : ∀ u : E, ⟪u,∑ j, faceMatrix A i j • A j⟫ = 0 from inner_self_eq_zero.mp (H _)
  intro u
  rw [inner_sum]
  simp only [real_inner_smul_right]
  change ∑ j, faceMatrix A i j*projectSites A u j = 0
  rw [face_action,cell_flux ha,cellLinear,hc i u,cellMass,probG,projectSites,div_mul_eq_mul_div,
    sub_self]

theorem affine_matrix [Nonempty ι] (hf : AffineIndependent ℝ A) (hc : Centroidal A) (i j : ι) :
    faceMatrix A i j = cellMass A i * cellMass A j := by
  refine hf.eq_of_sum_eq_sum (w₁:=faceMatrix A i) (w₂:=fun j => cellMass A i * cellMass A j)
    (s:=Finset.univ) ?_ ?_ j (Finset.mem_univ j)
  · rw [face_rows,← Finset.mul_sum,total_mass hf.injective,mul_one]
  simp_rw [mul_smul]
  rw [face_centers hf.injective hc,← Finset.smul_sum,weighted_center hf.injective hc,smul_zero]

theorem affine_rigidity [Nontrivial ι] (hf : AffineIndependent ℝ A) (hc : Centroidal A) :
    (∀ i, cellMass A i = 1/(Fintype.card ι : ℝ)) ∧
    (∑ i, A i = 0) ∧ ∃ t : ℝ, 0 < t ∧ simplexGram A t :=
  (gaussian_rigidity hf.injective hc (two_site_of_rank_one (affine_matrix hf hc))).2

end Lloyd.Geometry
#print axioms Lloyd.Geometry.cell_flux
#print axioms Lloyd.Geometry.affine_rigidity
