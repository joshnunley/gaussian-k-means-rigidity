import NearCompactness
import CompactCoordinates
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Module
variable [Fintype ι] [Nontrivial ι] [DecidableEq ι]

def target (i j : ι) := bestScale ι ^ 2 *
  ((if i=j then (1:ℝ) else 0) - 1/(Fintype.card ι:ℝ))

def GramClose (A : ι → E) (ε : ℝ) : Prop :=
  ∀ i j, |⟪A i,A j⟫ - target i j| < ε

omit [DecidableEq ι] in
theorem dim_max (A : ι → EuclideanSpace ℝ ι) :
    2*gain A ≤ explained ι := by
  classical
  have hd : Fintype.card ι - 1 ≤ finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]; omega
  obtain ⟨C,hC,_,_,he⟩ := optimal_value hd
  have h := hC A
  rw [he,distortion_identity] at h
  linarith only [h]

theorem gram_open {C : ι → E} (hg : simplexGram C (bestScale ι)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ B in 𝓝 C, GramClose B ε := by
  unfold GramClose
  simp only [eventually_all]
  intro i j
  have hc := (((continuous_apply i : Continuous (fun B : ι → E => B i)).inner
    (continuous_apply j)).sub (continuous_const (y:=target i j))).abs
  refine hc.continuousAt.eventually (gt_mem_nhds ?_)
  change |⟪C i,C j⟫-target i j| < ε
  rw [hg i j,target,sub_self,abs_zero]
  exact he

theorem stable_in_k (ι : Type*) [Fintype ι] [Nontrivial ι] [DecidableEq ι]
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : ι → EuclideanSpace ℝ ι,
      explained ι ≤ 2 * gain A + δ → GramClose A ε := by
  by_contra! h
  choose A hA hn using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have hl : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Fintype.card ι - 1 ≤ finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]; omega
  obtain ⟨C,φ,_,ht,hC⟩ := near_compact (A:=A) hl (fun n B => by
    have hp : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    linarith only [dim_max B,hA n,hp])
  have hm : IsLocalMin distortion C := local_min_gain.mpr (Eventually.of_forall hC)
  have hc := (optima hd C).2.1.mp hm
  obtain ⟨n,hg⟩ := (ht.eventually (gram_open hc he)).exists
  exact hn (φ n) hg

universe u

/-- Uniform in the dimension and the ambient inner-product space.
The modulus is existential and depends only on k and ε. -/
theorem stable_gram (ι : Type*) [Fintype ι] [Nontrivial ι] [DecidableEq ι]
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Type u) [NormedAddCommGroup D] [InnerProductSpace ℝ D]
      [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] (A : ι → D),
      distortion A ≤ (finrank ℝ D:ℝ) - explained ι + δ → GramClose A ε := by
  obtain ⟨δ,hδ,h⟩ := stable_in_k ι he
  refine ⟨δ,hδ,?_⟩
  intro D _ _ _ _ _ A hA
  obtain ⟨B,hB⟩ := compress A
  have hv : gain B = gain A := revenue_transfer hB 0
  rw [distortion_identity] at hA
  have hc := h B (by linarith only [hv,hA])
  intro i j
  rw [← hB]
  exact hc i j

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


omit [DecidableEq ι] in
theorem all_dimensions_bound (A : ι → E) :
    (finrank ℝ E:ℝ) - explained ι ≤ distortion A := by
  obtain ⟨B,hB⟩ := compress A
  have hv : gain B = gain A := revenue_transfer hB 0
  rw [distortion_identity,← hv]
  linarith only [dim_max B]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.stable_gram
#print axioms Lloyd.Geometry.all_dimensions_bound
