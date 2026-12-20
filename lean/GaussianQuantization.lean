import PairwiseOptima
import IndependentMaximum
import UniformStability

/-!
# Population Gaussian quantization

The main statements use normalized integrals of squared distances.
The only data supplied by the user are the sites in the indicated space.
PairLocal allows the ambient tuple to have coincidences. The other
test, TwoSite, is a matrix test on distinct centroidal sites.
-/
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}

open Module
variable [Nontrivial ι]

theorem normal_mass : normalMass = Real.sqrt (2*Real.pi) := by
  unfold normalMass bell
  rw [integral_gaussian,show Real.pi / (1/2) = 2*Real.pi by ring]

omit [DecidableEq ι] in
theorem scale_positive : 0 < bestScale ι := by
  classical
  have hd : Fintype.card ι - 1 ≤ finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]; omega
  obtain ⟨_,_,hp,_⟩ := optimal_value hd
  exact hp

/-- The dimension-free distortion bound with its full equality case. -/
theorem sharp_bound (A : ι → E) :
    (finrank ℝ E:ℝ) - explained ι ≤ distortion A ∧
    (distortion A = (finrank ℝ E:ℝ) - explained ι ↔ simplexGram A (bestScale ι)) := by
  refine ⟨all_dimensions_bound A,?_,?_⟩
  · intro he
    obtain ⟨B,hB⟩ := compress A
    have hv : gain B = gain A := revenue_transfer hB 0
    have hd : Fintype.card ι - 1 ≤ finrank ℝ (EuclideanSpace ℝ ι) := by
      rw [finrank_euclideanSpace]; omega
    have hg := (optima hd B).2.2.mpr (by
      rw [distortion_identity,hv]
      rw [distortion_identity] at he
      linarith only [he])
    exact fun i j => (hB i j).symm.trans (hg i j)
  intro hg
  have hf := gram_affine scale_positive hg
  have hd := ((affineIndependent_iff_le_finrank_vectorSpan ℝ A (card_eq_dim ι)).mp hf).trans
    (Submodule.finrank_le _)
  exact distortion_of_gram hd hg

theorem strict_below (hd : finrank ℝ E < Fintype.card ι - 1) (A : ι → E) :
    (finrank ℝ E:ℝ) - explained ι < distortion A := by
  apply lt_of_le_of_ne (sharp_bound A).1
  intro he
  have hf := gram_affine scale_positive ((sharp_bound A).2.mp he.symm)
  exact not_le.mpr hd (((affineIndependent_iff_le_finrank_vectorSpan ℝ A (card_eq_dim ι)).mp
    hf).trans (Submodule.finrank_le _))

/-- Local and global tests are equivalent once there is room for the simplex. -/
theorem classification (hd : Fintype.card ι - 1 ≤ finrank ℝ E) (A : ι → E) :
    (PairLocal A ↔ ∀ B : ι → E, distortion A ≤ distortion B) ∧
    ((∀ B : ι → E, distortion A ≤ distortion B) ↔ IsLocalMin distortion A) ∧
    (IsLocalMin distortion A ↔ simplexGram A (bestScale ι)) ∧
    (simplexGram A (bestScale ι) ↔ distortion A = (finrank ℝ E:ℝ) - explained ι) :=
  ⟨pair_local_iff_global hd,optima hd A⟩

theorem centroidal_tests (ha : Function.Injective A) (hc : Centroidal A) :
    (TwoSite (faceMatrix A) ↔ AffineIndependent ℝ A) ∧
    (AffineIndependent ℝ A ↔ simplexGram A (bestScale ι)) := by
  refine ⟨two_site_characterization ha hc,?_,gram_affine scale_positive⟩
  intro hf
  obtain ⟨_,_,t,ht,hg⟩ := affine_rigidity hf hc
  exact (gram_scale ha hc ht hg).1 ▸ hg

theorem pair_dimension (h : PairLocal A) :
    finrank ℝ (vectorSpan ℝ (range A)) = min (finrank ℝ E) (Fintype.card ι - 1) := by
  rcases subsingleton_or_nontrivial E with hE|hE
  · have h0 : finrank ℝ E = 0 := finrank_zero_of_subsingleton
    rw [h0, Nat.zero_min]
    exact Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans h0.le)
  exact h.full_rank

end Lloyd.Geometry
#print axioms Lloyd.Geometry.pair_dimension
#print axioms Lloyd.Geometry.sharp_bound
#print axioms Lloyd.Geometry.strict_below
#print axioms Lloyd.Geometry.classification
#print axioms Lloyd.Geometry.centroidal_tests
#print axioms Lloyd.Geometry.PairLocal.full_rank
#print axioms Lloyd.Geometry.min_exists
#print axioms Lloyd.Geometry.normal_mass
#print axioms Lloyd.Geometry.scale_positive
