import PairTests
import LiftLimit
import Patch

/-!
# From section identities to rigidity

This module links the analytic and geometric arguments. In particular
the determinant inequalities and equality of masses are derived here.
The analytic inputs are separated into PairData and SectionLaw.
GaussianRigidity constructs both objects from the actual sites.
-/

open Finset MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Face

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For the original tuple, the section densities integrate to the
cell masses, a strictly feasible slice has positive density, and
vanishing log-concavity gap forces equality of transverse sections.
The last is the strict Gaussian equality theorem used in the paper. -/
structure SectionLaw (A : ι → E) (p : ι → ℝ) (i j : ι) (U : Layers) where
  D : LimitPair U
  mass_i : (∫ s in Ioi (0:ℝ), D.f.f s) = p i
  mass_j : (∫ s in Ioi (0:ℝ), D.g.f s) = p j
  strict : ∀ s, 0 < s → StrictSection A i j s → 0 < D.f.f s
  equality : ∀ s, 0 < s → 0 < D.f.f s → 0 < D.g.f s →
    gap (D.H s s) = 0 → SectionInclusions A i j s

/-- The lifts need only be provided for positive limiting diagonals.
Creation of the limiting sections can wait until every facet is known
to be genuine, so that a vanishing transverse normal is excluded. -/
structure PairData (A : ι → E) (p : ι → ℝ) (B : ι → ι → ℝ) (i j : ι) where
  U : Layers
  first : U.Di = B i i
  second : U.Dj = B j j
  weight : U.w = B i j
  facet : 0 < B i j → Facet A i j
  sections : (∀ r s, r ≠ s → Facet A r s) → SectionLaw A p i j U

variable {A : ι → E} {p : ι → ℝ} {B : ι → ι → ℝ}

theorem PairData.test {i j : ι} (P : PairData A p B i j)
    (h : B i j ^ 2 ≤ B i i * B j j) : P.U.w^2 ≤ P.U.Di * P.U.Dj := by
  rwa [P.first, P.second, P.weight]

variable [Fintype ι] [DecidableEq ι]

def simplexGram (A : ι → E) (t : ℝ) : Prop :=
  ∀ i j, ⟪A i,A j⟫ = t^2 * ((if i = j then (1:ℝ) else 0) - 1/Fintype.card ι)

/-- The principal rigidity implication, before evaluating the
one-dimensional Gaussian expected maximum. The result includes the
full matrix identity, not just the classification of the sites. -/
theorem rigidity [Nontrivial ι]
    (hinj : Function.Injective A)
    (hp : ∀ i, 0 < p i) (total : ∑ i, p i = 1)
    (center : ∑ i, p i • A i = 0)
    (rows : ∀ i, ∑ j, B i j = p i)
    (data : ∀ i j, i ≠ j → 0 < B i i → 0 < B j j → PairData A p B i j)
    (tests : TwoSite B) :
    (∀ i j, B i j = p i * p j) ∧ (∀ i, p i = 1/(Fintype.card ι : ℝ)) ∧
    (∑ i, A i = 0) ∧ ∃ t : ℝ, 0 < t ∧ simplexGram A t := by
  have hd := diagonal_pos hp rows tests
  have ht := determinant hp rows tests
  let P (i j : ι) (h : i ≠ j) := data i j h (hd i) (hd j)
  have tight (i j : ι) (h : i ≠ j) :
      B i j^2 = B i i * B j j ∧ 0 < B i j := by
    let R := P i j h
    have h0 := R.U.tight_positive (R.test (ht i j))
    rwa [R.first,R.second,R.weight] at h0
  have fac (i j : ι) (h : i ≠ j) : Facet A i j :=
    (P i j h).facet (tight i j h).2
  have same (i j : ι) : p i = p j := by
    by_cases h : i = j
    · rw [h]
    let R := P i j h
    let S := R.sections fac
    rw [← S.mass_i,← S.mass_j]
    exact S.D.mass (R.test (ht i j))
  have sections (i j : ι) (h : i ≠ j) (s : ℝ) (hs : 0 < s)
      (hs' : StrictSection A i j s) : SectionInclusions A i j s := by
    let R := P i j h
    let S := R.sections fac
    have hx := S.strict _ hs hs'
    obtain ⟨he,hg⟩ := S.D.equal_at (R.test (ht i j)) hs hx
    exact S.equality _ hs hx (he ▸ hx) hg
  have he := equal_edges A hinj (fun i j k hij hik hjk =>
    patch A hij hik hjk hinj (fac i j hij) (fac i k hik) (fac j k hjk) (sections i j hij))
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  have hc := center_of_equal_mass A p hp same center a
  refine ⟨rank_one_of_tight total rows ?_ ?_, ?_, hc, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      exact (hd i).le
    exact (tight i j h).2.le
  · intro i j
    by_cases h : i = j
    · rw [h,sq]
    exact (tight i j h).1
  · intro i
    have hk : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hm := (Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => same i j)).trans total
    rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_comm] at hm
    exact (eq_div_iff hk.ne').mpr hm
  · let d := ‖A a - A b‖^2
    have hpos : 0 < d/2 := half_pos (sq_pos_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hab))))
    refine ⟨Real.sqrt (d/2),Real.sqrt_pos_of_pos hpos,fun i j => ?_⟩
    rw [Real.sq_sqrt hpos.le]
    exact gram_of_equal_edges A hc (fun x y h => he x y a b h hab) i j

/-- Stationarity along the dilation curve fixes the scale of the simplex.
Here b is E(max Z_i) and c is 1-1/k. -/
theorem stationary_scale {t b c : ℝ} (hc : 0 < c)
    (h : HasDerivAt (fun u : ℝ => u*b - u^2*c/2) 0 t) :
    t = b/c ∧ t*b - t^2*c/2 = b^2/(2*c) := by
  have hd := hasDerivAt_id' t
  have hd' := (hd.mul_const b).sub (((hd.pow 2).mul_const c).div_const 2)
  have he := h.unique hd'
  have ht : t = b/c := by rw [eq_div_iff hc.ne']; linarith
  exact ⟨ht,(optimal_scale b c t hc).2.mpr ht⟩

end Lloyd.Geometry
#print axioms Lloyd.Geometry.rigidity
#print axioms Lloyd.Geometry.stationary_scale
