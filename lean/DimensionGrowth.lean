import OptimalClassification
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}

open Module WithLp

/-- Explained variance is strictly improvable by one more independent
normal coordinate whenever the simplex dimension has not been reached. -/
theorem strict_growth [Nontrivial ι] (hd : finrank ℝ E < Fintype.card ι-1)
    (A : ι → E) : ∃ B : ι → WithLp 2 (E × ℝ),
      (finrank ℝ E:ℝ) - distortion A <
        (finrank ℝ (WithLp 2 (E × ℝ)):ℝ) - distortion B := by
  obtain ⟨B,hB⟩ := max_exists ι (WithLp 2 (E × ℝ))
  let C (i : ι) := toLp 2 (A i,(0:ℝ))
  have he : gain C = gain A := prod_left A 0
  have hu : Spare C (toLp 2 ((0:E),(1:ℝ))) := by
    constructor
    · apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
      simp
    intro i
    simp [C,WithLp.prod_inner_apply]
  have hne : gain C ≠ gain B := by
    intro h
    have hm : IsLocalMax gain C := Eventually.of_forall fun D => (hB D).trans_eq h.symm
    have ha := distinct_local hm
    have hc := local_centroid ha hm
    obtain ⟨_,_,_,t,ht,hg⟩ := gaussian_rigidity ha hc (spare_tests ha hm hu)
    have hA : simplexGram A t := fun i j => by
      simpa only [C,WithLp.prod_inner_apply,inner_zero_left,add_zero] using hg i j
    exact not_le.mpr hd (((affineIndependent_iff_le_finrank_vectorSpan ℝ A (card_eq_dim ι)).mp
      (gram_affine ht hA)).trans (Submodule.finrank_le _))
  have h := lt_of_le_of_ne (hB C) hne
  refine ⟨B,?_⟩
  rw [distortion_identity,distortion_identity]
  linarith only [he,h]

theorem optimal_orbit [Nontrivial ι] (hd : Fintype.card ι - 1 ≤ finrank ℝ E)
    {A B : ι → E} (ha : IsLocalMin distortion A) (hb : IsLocalMin distortion B) :
    ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i, T (A i) = B i :=
  aligned ((optima hd A).2.1.mp ha) ((optima hd B).2.1.mp hb)

theorem two_site_characterization [Nontrivial ι] (ha : Function.Injective A)
    (hc : Centroidal A) :
    TwoSite (faceMatrix A) ↔ AffineIndependent ℝ A := by
  refine ⟨fun ht => ?_,fun hf => two_site_of_rank_one (affine_matrix hf hc)⟩
  obtain ⟨_,_,_,t,hp,hg⟩ := gaussian_rigidity ha hc ht
  exact gram_affine hp hg

end Lloyd.Geometry
#print axioms Lloyd.Geometry.strict_growth
#print axioms Lloyd.Geometry.optimal_orbit
#print axioms Lloyd.Geometry.two_site_characterization
