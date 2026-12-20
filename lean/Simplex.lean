import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From equal transverse sections to a regular simplex

The analytic input is equality of the two sections and their midpoint at
each matched gap.  The topological argument first transfers a binding face
constraint.  The remaining arguments are intrinsic in the ambient real
inner product space.  k=2 is included.
-/

open Finset Filter Set Topology
open scoped RealInnerProductSpace
namespace Lloyd.Geometry

/-- If a tight constraint is the only tight constraint of one section,
and the midpoint belongs to the same feasible set, the constraint is tight
in the other section as well. The boundary hypothesis is relative to X. -/
theorem transfer_tight {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (before after : ι → X → ℝ) (x : X) (i : ι)
    (hcont : ∀ j, ContinuousAt (fun t => before j t + after j t) x)
    (hzero : before i x = 0)
    (hstrict : ∀ j, j ≠ i → 0 < before j x)
    (hfeas : ∀ j, 0 ≤ after j x)
    (hboundary : ¬ ∀ᶠ t in 𝓝 x, ∀ j, 0 ≤ before j t)
    (hmid : ∀ t, (∀ j, 0 ≤ before j t + after j t) → ∀ j, 0 ≤ before j t) :
    after i x = 0 := by
  by_contra h
  have hp : ∀ j, 0 < before j x + after j x := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [hzero] using lt_of_le_of_ne (hfeas i) (Ne.symm h)
    · exact add_pos_of_pos_of_nonneg (hstrict j hj) (hfeas j)
  have ht : ∀ᶠ t in 𝓝 x, ∀ j, 0 ≤ before j t + after j t := by
    rw [eventually_all]
    intro j
    exact ((hcont j).eventually (lt_mem_nhds (hp j))).mono (fun _ ht => le_of_lt ht)
  exact hboundary (ht.mono hmid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normal displacement between the two gap sections. -/
theorem equidistant_of_slack {a b c : E} {s : ℝ} (hs : 0 < s)
    (hab : a ≠ b)
    (h : s - 2*s / ‖a-b‖^2 * ⟪a-c,a-b⟫ = 0) :
    ‖a-c‖^2 = ‖b-c‖^2 := by
  have hz := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab))
  have ht : 2 * ⟪a-c,a-b⟫ = ‖a-b‖^2 := by
    rw [div_mul_eq_mul_div, sub_eq_zero] at h
    have hh := (eq_div_iff hz).mp h
    apply mul_left_cancel₀ hs.ne'
    linarith
  have hn := norm_sub_sq_real (a-c) (a-b)
  rw [sub_sub_sub_cancel_left] at hn
  linarith

variable {ι : Type*} (A : ι → E)

/-- The same face-patch argument for every ordered triple controls every
edge, including disjoint pairs. -/
theorem equal_edges (hinj : Function.Injective A)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
       ∃ s : ℝ, 0 < s ∧ s - 2*s / ‖A i-A j‖^2 * ⟪A i-A k,A i-A j⟫ = 0)
    (i j k l : ι) (hij : i ≠ j) (hkl : k ≠ l) :
    ‖A i - A j‖^2 = ‖A k - A l‖^2 := by
  have wedge : ∀ a b c, a ≠ c → b ≠ c → ‖A a-A c‖^2 = ‖A b-A c‖^2 := by
    intro a b c hac hbc
    by_cases hab : a = b
    · rw [hab]
    obtain ⟨s, hs, he⟩ := h a b c hab hac hbc
    exact equidistant_of_slack hs (hinj.ne hab) he
  by_cases hkj : k = j
  · subst k
    rw [norm_sub_rev (A j) (A l)]
    exact wedge i l j hij hkl.symm
  calc
    _ = ‖A k-A j‖^2 := wedge i k j hij hkj
    _ = ‖A j-A k‖^2 := by rw [norm_sub_rev]
    _ = ‖A l-A k‖^2 := wedge j l k (Ne.symm hkj) hkl.symm
    _ = _ := by rw [norm_sub_rev]

variable [Fintype ι] [DecidableEq ι]

/-- Double centering of the squared distance matrix, entry by entry. -/
theorem gram_of_equal_edges {d : ℝ} (hA : ∑ i, A i = 0)
    (hedge : ∀ i j, i ≠ j → ‖A i-A j‖^2 = d)
    (i j : ι) :
    ⟪A i,A j⟫ = d/2 * ((if i = j then (1:ℝ) else 0) - 1/Fintype.card ι) := by
  let _ : Nonempty ι := ⟨i⟩
  have hk : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hd : ∀ x y, ‖A x - A y‖^2 = d - (if x=y then d else 0) := by
    intro x y
    by_cases h : x = y
    · simp [h]
    · simp [h, hedge x y h]
  have rows (x : ι) : (Fintype.card ι : ℝ) * ‖A x‖^2 + ∑ y, ‖A y‖^2 =
      (Fintype.card ι : ℝ)*d - d := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun y _ => (norm_sub_sq_real (A x) (A y)).symm.trans (hd x y))
    simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← inner_sum,
      hA, inner_zero_right, mul_zero, sub_zero, sum_const, card_univ, nsmul_eq_mul,
      Fintype.sum_ite_eq] at hs
    exact hs
  have same (x : ι) : ‖A x‖^2 = ‖A i‖^2 := by
    apply mul_left_cancel₀ hk.ne'
    linarith [rows x, rows i]
  have total : (∑ y, ‖A y‖^2) = (Fintype.card ι : ℝ) * ‖A i‖^2 := by
    rw [Finset.sum_congr rfl (fun y _ => same y)]
    simp
  have hr := rows i
  rw [total] at hr
  have he := hd i j
  rw [norm_sub_sq_real, same j] at he
  split_ifs at he ⊢ <;> field_simp <;> nlinarith

omit [DecidableEq ι] in
/-- Centering follows from equal positive masses and a vanishing weighted sum. -/
theorem center_of_equal_mass (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hm : ∀ i j, p i = p j)
    (hc : ∑ i, p i • A i = 0) (i : ι) : ∑ j, A j = 0 := by
  have ht : p i • ∑ j, A j = 0 := by
    rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl (fun j _ => by rw [hm i j] : ∀ j ∈ Finset.univ,
      p i • A j = p j • A j)).trans hc
  exact (smul_eq_zero.mp ht).resolve_left (hp i).ne'

/-- The scalar scale optimization, with no need for a differentiability
assumption on the score beyond the displayed quadratic identity. -/
theorem optimal_scale (b c t : ℝ) (hc : 0 < c) :
    (t*b - t^2*c/2 ≤ b^2/(2*c)) ∧
    (t*b - t^2*c/2 = b^2/(2*c) ↔ t = b/c) := by
  have h : b^2/(2*c) - (t*b - t^2*c/2) = (t*c-b)^2/(2*c) := by
    field_simp
    ring
  refine ⟨sub_nonneg.mp (h.symm ▸ (by positivity : 0 ≤ (t*c-b)^2/(2*c))), ?_⟩
  rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, h, div_eq_zero_iff, sq_eq_zero_iff,
    sub_eq_zero, eq_div_iff hc.ne']
  simp [hc.ne']

end Lloyd.Geometry
#print axioms Lloyd.Geometry.transfer_tight
#print axioms Lloyd.Geometry.equal_edges
#print axioms Lloyd.Geometry.gram_of_equal_edges
#print axioms Lloyd.Geometry.center_of_equal_mass
#print axioms Lloyd.Geometry.optimal_scale
