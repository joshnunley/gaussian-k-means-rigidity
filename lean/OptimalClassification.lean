import GaussianDistortion
import OptimalScale
import LocalClassification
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

omit [DecidableEq ι] in
theorem local_min_gain :
    IsLocalMin distortion A ↔ IsLocalMax gain A := by
  simp only [IsLocalMin,IsLocalMax,IsMinFilter,IsMaxFilter,distortion_identity]
  exact eventually_congr (Eventually.of_forall fun _ => by constructor <;> intro h <;> linarith)

theorem min_exists (ι E : Type*) [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ A : ι → E, ∀ B : ι → E, distortion A ≤ distortion B := by
  obtain ⟨A,hA⟩ := max_exists ι E
  exact ⟨A,fun B => by rw [distortion_identity,distortion_identity]; linarith only [hA B]⟩

theorem local_optimal_gram (hd : Fintype.card ι - 1 ≤ finrank ℝ E)
    (hm : IsLocalMin distortion A) :
    0 < bestScale ι ∧ simplexGram A (bestScale ι) ∧
    distortion A = (finrank ℝ E:ℝ) - explained ι := by
  obtain ⟨hf,hc,_,_,_,t,ht,hg⟩ := local_classification hd (local_min_gain.mp hm)
  obtain ⟨hs,he⟩ := gram_scale hf.injective hc ht hg
  rw [← hs,distortion_identity,he]
  exact ⟨ht,hg,rfl⟩

theorem optimal_value (hd : Fintype.card ι - 1 ≤ finrank ℝ E) :
    ∃ C : ι → E, (∀ B : ι → E, distortion C ≤ distortion B) ∧
      0 < bestScale ι ∧ simplexGram C (bestScale ι) ∧
      distortion C = (finrank ℝ E:ℝ) - explained ι := by
  obtain ⟨C,hC⟩ := min_exists ι E
  exact ⟨C,hC,local_optimal_gram hd (Eventually.of_forall hC)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial ι] in
theorem aligned {B : ι → E} {t : ℝ} (hA : simplexGram A t) (hB : simplexGram B t) :
    ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i, T (A i) = B i :=
  align (fun i j => (hA i j).trans (hB i j).symm)

theorem distortion_of_gram (hd : Fintype.card ι - 1 ≤ finrank ℝ E)
    (hg : simplexGram A (bestScale ι)) :
    distortion A = (finrank ℝ E:ℝ) - explained ι := by
  obtain ⟨B,_,_,hB,he⟩ := optimal_value hd
  have hg' : gain A = gain B :=
    gram_revenue (fun i j => (hg i j).trans (hB i j).symm) 0
  rw [← he,distortion_identity,distortion_identity,hg']

/-- Classification of the actual population distortion, including
non-distinct competitors and local optima on the full tuple space. -/
theorem optima (hd : Fintype.card ι - 1 ≤ finrank ℝ E) (A : ι → E) :
    ((∀ B : ι → E, distortion A ≤ distortion B) ↔ IsLocalMin distortion A) ∧
    (IsLocalMin distortion A ↔ simplexGram A (bestScale ι)) ∧
    (simplexGram A (bestScale ι) ↔ distortion A = (finrank ℝ E:ℝ) - explained ι) := by
  obtain ⟨C,hC,_,_,he⟩ := optimal_value hd
  have h₁ : (∀ B : ι → E, distortion A ≤ distortion B) → IsLocalMin distortion A :=
    fun h => Eventually.of_forall h
  have h₂ : IsLocalMin distortion A → simplexGram A (bestScale ι) :=
    fun h => (local_optimal_gram hd h).2.1
  have h₃ : simplexGram A (bestScale ι) → distortion A = (finrank ℝ E:ℝ) - explained ι :=
    distortion_of_gram hd
  have h₄ : distortion A = (finrank ℝ E:ℝ) - explained ι → ∀ B : ι → E, distortion A ≤ distortion B :=
    fun h B => by rw [h,← he]; exact hC B
  exact ⟨⟨h₁,h₄ ∘ h₃ ∘ h₂⟩,⟨h₂,h₁ ∘ h₄ ∘ h₃⟩,⟨h₃,h₂ ∘ h₁ ∘ h₄⟩⟩

theorem affine_optimal (hf : AffineIndependent ℝ A) (hc : Centroidal A) :
    ∀ B : ι → E, distortion A ≤ distortion B := by
  have hd := ((affineIndependent_iff_le_finrank_vectorSpan ℝ A (card_eq_dim ι)).mp hf).trans
    (Submodule.finrank_le _)
  obtain ⟨_,_,t,ht,hg⟩ := affine_rigidity hf hc
  have h := (gram_scale hf.injective hc ht hg).1
  exact (optima hd A).1.mpr ((optima hd A).2.1.mpr (h ▸ hg))

end Lloyd.Geometry
#print axioms Lloyd.Geometry.optimal_value
#print axioms Lloyd.Geometry.optima
#print axioms Lloyd.Geometry.affine_optimal
