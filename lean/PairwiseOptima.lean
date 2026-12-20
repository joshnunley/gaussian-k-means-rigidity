import TwoSiteEscape
import DimensionGrowth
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

/-- Local optimality after freezing every label outside the selected pair.
Thresholds defining the neighborhoods may depend on the pair. -/
def PairLocal (A : ι → E) : Prop :=
  ∀ i j : ι, ∀ᶠ B in 𝓝 A, (∀ k, i ≠ k → j ≠ k → B k = A k) → distortion A ≤ distortion B

theorem PairLocal.component (hp : PairLocal A) (i : ι) :
    ∀ᶠ b in 𝓝 (A i), gain (Function.update A i b) ≤ gain A := by
  have ht : Tendsto (Function.update A i) (𝓝 (A i)) (𝓝 A) := by
    simpa only [Function.update_eq_self] using (update_cont A i).continuousAt (x:=A i) |>.tendsto
  filter_upwards [ht.eventually (hp i i)] with b hb
  have h := hb (fun _ hk _ => Function.update_of_ne hk.symm _ _)
  rw [distortion_identity,distortion_identity] at h
  linarith only [h]

theorem PairLocal.distinct [Nontrivial E] (hp : PairLocal A) : Function.Injective A := by
  intro i j he
  by_contra hij
  have hn : {x | gain (Function.update A i x) ≤ gain A} ∈ 𝓝 (A i) := hp.component i
  obtain ⟨x,hx,hout⟩ := (infinite_of_mem_nhds _ hn).exists_notMem_finite (Set.finite_range A)
  exact not_le.mpr (replace_duplicate hij he hout) hx

theorem PairLocal.single (hp : PairLocal A) (ha : Function.Injective A) (i : ι) :
    IsLocalMax (pay A i) (A i) := by
  filter_upwards [hp.component i] with b hb
  have he := (pay_lower ha (Function.update A i b)).trans hb
  rw [← pay_tight ha,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => pay A j (A j)) (Finset.mem_univ i),
    Function.update_self] at he
  have h : ∑ k ∈ Finset.univ.erase i, pay A k (Function.update A i b k) =
      ∑ k ∈ Finset.univ.erase i, pay A k (A k) := Finset.sum_congr rfl fun k hk =>
    by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [h] at he
  exact (add_le_add_iff_right _).mp he

theorem PairLocal.centroid (hp : PairLocal A) (ha : Function.Injective A) : Centroidal A := by
  intro i u
  have ht : Tendsto (fun t : ℝ => A i+t • u) (𝓝 0) (𝓝 (A i)) := by
    have h : Continuous (fun t : ℝ => A i + t • u) := by fun_prop
    simpa only [zero_smul,add_zero] using h.continuousAt (x:=0) |>.tendsto
  have hx : IsLocalMax (fun t : ℝ => pay A i (A i + t • u)) 0 := by
    simp only [IsLocalMax,IsMaxFilter,zero_smul,add_zero]
    exact ht.eventually (hp.single ha i)
  have he := sub_eq_zero.mp (hx.hasDerivAt_eq_zero (pay_deriv A i u))
  rw [cellLinear,cellMass,probG,div_mul_eq_mul_div] at he
  exact (div_left_inj' (normalizer_pos _).ne').mp he

theorem PairLocal.full_rank [Nontrivial E] (hp : PairLocal A) :
    finrank ℝ (vectorSpan ℝ (range A)) = min (finrank ℝ E) (Fintype.card ι-1) := by
  have hd := Submodule.finrank_le (vectorSpan ℝ (range A))
  have hr := finrank_vectorSpan_range_le ℝ A (card_eq_dim ι)
  apply le_antisymm (le_min hd hr)
  by_cases he : finrank ℝ (vectorSpan ℝ (range A)) < finrank ℝ E
  · have ha := hp.distinct
    have hc := hp.centroid ha
    obtain ⟨u,hu⟩ := spare_of_rank ha hc he
    by_cases ht : TwoSite (faceMatrix A)
    · exact (min_le_right ..).trans ((affineIndependent_iff_le_finrank_vectorSpan
        ℝ A (card_eq_dim ι)).mp ((two_site_characterization ha hc).mp ht))
    have hg : ¬simplexGram A (bestScale ι) := by
      intro h
      obtain ⟨i,j,hij⟩ := exists_pair_ne ι
      have hz : bestScale ι ≠ 0 := by
        intro hz
        have hall (k : ι) : A k = 0 := inner_self_eq_zero.mp (by rw [h k k,hz]; ring)
        exact ha.ne hij ((hall i).trans (hall j).symm)
      have h' : simplexGram A |bestScale ι| := fun i j => by rw [h i j,sq_abs]
      exact ht ((two_site_characterization ha hc).mpr (gram_affine (abs_pos.mpr hz) h'))
    obtain ⟨i,j,v,c,hc',hv,hgain⟩ := two_site_escape ha hc hu hg
    have ht : Tendsto (pushSites A u v) (𝓝[≠] (0:ℝ)) (𝓝 A) := by
      have hh := (push_cont A u v 1).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)))
      simpa only [Nat.cast_one,one_mul] using hh
    obtain ⟨t,h₁,h₂⟩ := (hgain.and (ht.eventually (hp i j))).exists
    have hw := h₂ fun k hi hj => by simp [pushSites,hv k hi hj]
    linarith only [hw,h₁,mul_nonneg hc'.le (sq_nonneg t)]
  exact (min_le_left ..).trans (le_of_not_gt he)

theorem pair_local_iff_global (hd : Fintype.card ι - 1 ≤ finrank ℝ E) :
    PairLocal A ↔ ∀ B : ι → E, distortion A ≤ distortion B := by
  refine ⟨fun hp => ?_,fun hg _ _ => Eventually.of_forall fun B _ => hg B⟩
  have hd' : 0 < finrank ℝ E := by
    have hk := Fintype.one_lt_card (α:=ι)
    omega
  let : Nontrivial E := Module.finrank_pos_iff.mp hd'
  have hf : AffineIndependent ℝ A := by
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ A (card_eq_dim ι),hp.full_rank,min_eq_right hd]
  exact affine_optimal hf (hp.centroid hf.injective)

end Lloyd.Geometry
#print axioms Lloyd.Geometry.pair_local_iff_global
