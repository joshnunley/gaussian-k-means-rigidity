import GaussianQuantiles
import GaussianSeparation
import GaussianParts

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A B C : Set E} {r : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dist_sep {L : E →L[ℝ] ℝ} (hL : L ≠ 0) {s u : ℝ} {x y : E}
    (hx : s ≤ L x) (hy : L y ≤ u) :
    (s-u)/‖L‖ ≤ dist x y := by
  rw [dist_eq_norm,div_le_iff₀ (norm_pos_iff.mpr hL),mul_comm]
  apply le_trans _ (L.le_opNorm (x-y))
  rw [map_sub,Real.norm_eq_abs]
  exact (sub_le_sub hx hy).trans (le_abs_self _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cut_between (L : E →L[ℝ] ℝ) (h : Between A B C) (s t : ℝ) :
    Between (low L A s) (low L B t) (low L C ((s+t)/2)) ∧
    Between (high L A s) (high L B t) (high L C ((s+t)/2)) := by
  constructor
  · intro x hx y hy
    refine ⟨h x hx.1 y hy.1,?_⟩
    change L (half x y) ≤ (s+t)/2
    rw [half,map_smul,map_add,smul_eq_mul]
    linarith only [show L x ≤ s from hx.2, show L y ≤ t from hy.2]
  intro x hx y hy
  refine ⟨h x hx.1 y hy.1,?_⟩
  change (s+t)/2 ≤ L (half x y)
  rw [half,map_smul,map_add,smul_eq_mul]
  linarith only [show s ≤ L x from hx.2,show t ≤ L y from hy.2]

/-- A single cut suffices. If A protrudes beyond a supporting halfspace
of B, isolate a positive part of A at positive distance from all of B.
Match its mass fraction by a parallel cut in B. -/
theorem equality_subset (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (ca : Convex ℝ A) (cb : Convex ℝ B)
    (pa : 0 < amount A) (pb : 0 < amount B)
    (h : Between A B C) (he : amount A * amount B = amount C^2) : A ⊆ B := by
  intro x hx
  by_contra hn
  obtain ⟨L,u,hu,hx'⟩ := geometric_hahn_banach_closed_point cb hB hn
  obtain ⟨s,hs,hs'⟩ := exists_between hx'
  have hL : L ≠ 0 := by
    obtain ⟨y,hy⟩ := amount_pos pb
    intro h₀
    have ht := (hu y hy).trans hx'
    rw [h₀] at ht
    exact lt_irrefl (0:ℝ) ht
  have hp : 0 < (s-u)/‖L‖ := div_pos (sub_pos.mpr hs) (norm_pos_iff.mpr hL)
  by_cases hall : ∀ a ∈ A, s ≤ L a
  · exact he.not_lt (strict_midpoint hA hB hC h pa pb hp
      fun a ha b hb => dist_sep hL (hall a ha) (hu b hb).le)
  push Not at hall
  obtain ⟨y,hy,hy'⟩ := hall
  have ha₀ : 0 < amount (low L A s) :=
    (hits_open ca pa (isOpen_lt L.continuous (continuous_const (y:=s)))
      ⟨y,hy,hy'⟩).trans_le (amount_mono fun z ha => ⟨ha.1,(show L z < s from ha.2).le⟩)
  have ha₁ : 0 < amount (high L A s) :=
    (hits_open ca pa (isOpen_lt (continuous_const (y:=s)) L.continuous)
      ⟨x,hx,hs'⟩).trans_le (amount_mono fun z ha => ⟨ha.1,(show s < L z from ha.2).le⟩)
  let q := amount (high L A s) / amount A
  have hq : 0 < q := div_pos ha₁ pa
  have hq' : q < 1 := (div_lt_one pa).mpr (by linarith only [ha₀,cut_sum L hL hA s])
  obtain ⟨t,ht⟩ := mass_cut L hL hB (mul_pos hq pb) (mul_lt_of_lt_one_left pb hq')
  have hb₁ : 0 < amount (high L B t) := ht.symm ▸ mul_pos hq pb
  obtain ⟨hl,hh⟩ := cut_between L h s t
  exact compare_parts (cut_sum L hL hA s) (cut_sum L hL hB t) (cut_sum L hL hC ((s+t)/2))
    (amount_nonneg _) (amount_nonneg _) (div_mul_cancel₀ _ pa.ne').symm ht
    (midpoint (low_closed L hA s) (low_closed L hB t) (low_closed L hC _) hl)
    (strict_midpoint (high_closed L hA s) (high_closed L hB t) (high_closed L hC _)
      hh ha₁ hb₁ hp (fun _ ha b hb => dist_sep hL ha.2 (hu b hb.1).le)) he

theorem strict_equality (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (pa : 0 < amount A) (pb : 0 < amount B)
    (h : Between A B C) (he : amount A * amount B = amount C^2) :
    A = B ∧ C = A := by
  have hs : Between B A C := by
    intro x hx y hy
    rw [show half x y = half y x by unfold half; rw [add_comm]]
    exact h _ hy _ hx
  have he' : A = B := Subset.antisymm (equality_subset hA hB hC ca cb pa pb h he)
    (equality_subset hB hA hC cb ca pb pa hs (by rw [mul_comm,he]))
  subst B
  have hn := amount_nonneg C
  have hm : amount C = amount A := by nlinarith only [he,pa,hn]
  refine ⟨rfl,equal_of_mass cc (by rwa [hm]) hA ?_ hm⟩
  intro x hx
  have heq : half x x = x := by
    rw [half,← two_smul ℝ x,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
  exact heq ▸ h x hx x hx

end Lloyd.Gauss
#print axioms Lloyd.Gauss.equality_subset
#print axioms Lloyd.Gauss.strict_equality
