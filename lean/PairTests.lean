import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Linear algebra of the face tests

B denotes P-L. The two-site test is written as a quadratic form, with
the cross term already using symmetry. Zero diagonals are ruled out
before any division by a diagonal entry.
-/
open Finset
noncomputable section
namespace Lloyd.Geometry

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {B : ι → ι → ℝ}

def TwoSite (B : ι → ι → ℝ) : Prop :=
  ∀ (i j : ι) (x y : ℝ), 0 ≤ B i i * x^2 + 2*B i j*x*y + B j j*y^2

theorem diagonal_pos (hp : ∀ i, 0 < p i) (rows : ∀ i, ∑ j, B i j = p i)
    (h : TwoSite B) (i : ι) : 0 < B i i := by
  have h0 : 0 ≤ B i i := by simpa using h i i 1 0
  by_contra hn
  have he := le_antisymm (not_lt.mp hn) h0
  have hz (j : ι) : B i j = 0 := by
    by_contra hne
    have hy := h i j ((-B j j - 1)/(2*B i j)) 1
    have hc : 2*B i j*((-B j j-1)/(2*B i j)) = -B j j - 1 := by
      field_simp
    rw [he,hc] at hy
    linarith
  have hb := rows i
  simp only [hz, sum_const_zero] at hb
  exact (hp i).ne hb

theorem determinant (hp : ∀ i, 0 < p i) (rows : ∀ i, ∑ j, B i j = p i)
    (h : TwoSite B) (i j : ι) : B i j ^ 2 ≤ B i i * B j j := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (diagonal_pos hp rows h i)
  linarith [h i j (-(B i j)) (B i i)]

/-- At full affine span, the stationarity equations annihilate the
hyperplane perpendicular to p. This already determines every entry. -/
theorem rank_one_of_kill [DecidableEq ι] (total : ∑ i, p i = 1)
    (rows : ∀ i, ∑ j, B i j = p i)
    (kill : ∀ a : ι → ℝ, ∑ j, p j * a j = 0 → ∀ i, ∑ j, B i j * a j = 0)
    (i j : ι) : B i j = p i * p j := by
  let a (k : ι) := (if j = k then (1:ℝ) else 0) - p j
  have expand (w : ι → ℝ) : ∑ k, w k * a k = w j - (∑ k, w k) * p j := by
    simp [a, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hh := kill a (by rw [expand,total,one_mul,sub_self]) i
  rw [expand,rows] at hh
  exact sub_eq_zero.mp hh

omit [Fintype ι] in
theorem two_site_of_rank_one (h : ∀ i j, B i j = p i * p j) : TwoSite B := by
  intro i j x y
  simp only [h]
  nlinarith [sq_nonneg (p i*x + p j*y)]

/-- A separate route once the lifted deficits force every determinant to
vanish. Nonnegative face weights remove any relative sign ambiguity. -/
theorem rank_one_of_tight (total : ∑ i, p i = 1) (rows : ∀ i, ∑ j, B i j = p i)
    (hn : ∀ i j, 0 ≤ B i j) (he : ∀ i j, B i j^2 = B i i * B j j)
    (i j : ι) : B i j = p i * p j := by
  let r (i : ι) := Real.sqrt (B i i)
  have hr (a b : ι) : B a b = r a * r b := by
    unfold r
    rw [← Real.sqrt_mul (hn a a), ← he, Real.sqrt_sq (hn a b)]
  have hw (a : ι) : p a = r a * ∑ k, r k := by
    rw [← rows a, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => hr a k)
  have ht : (∑ k, r k) * (∑ k, r k) = 1 := by
    rw [Finset.sum_mul]
    exact (Finset.sum_congr rfl (fun k _ => (hw k).symm)).trans total
  calc
    _ = r i * r j := hr i j
    _ = (r i * ∑ k, r k) * (r j * ∑ k, r k) := by
      rw [mul_mul_mul_comm, ht, mul_one]
    _ = _ := by rw [← hw i,← hw j]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.determinant
#print axioms Lloyd.Geometry.rank_one_of_kill
#print axioms Lloyd.Geometry.rank_one_of_tight
