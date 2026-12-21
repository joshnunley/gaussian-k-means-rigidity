import JointNetLimit
open MeasureTheory Real Finset Filter Topology
noncomputable section
namespace Lloyd.Joint
namespace Cover
variable {E Ω : Type} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set E}
    {X : Ω → E → ℝ} {d i : ℕ} {r L : ℝ}

theorem union_bound (B : ℕ → Set Ω) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ i, μ.real (B i) ≤ u * (1/2:ℝ)^i) : μ.real (⋃ i, B i) ≤ 2*u := by
  have hs : HasSum (fun i : ℕ => u*(1/2:ℝ)^i) (2*u) := by
    rw [show 2*u = u * (1-1/2:ℝ)⁻¹ by ring]
    exact (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left u
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have ht := ENNReal.ofReal_tsum_of_nonneg (fun i : ℕ =>
    show 0 ≤ u*(1/2:ℝ)^i by positivity) hs.summable
  rw [hs.tsum_eq] at ht
  rw [ht]
  refine (measure_iUnion_le B).trans (ENNReal.tsum_le_tsum fun i => ?_)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr (h i)

variable {S : ℕ → Finset E} {j : ℕ}

theorem one_level (hd : 0 < d) (h : Tails X A μ d) (hr : 0 < r) (hL : 1 ≤ L)
    (hl : 3/r ≤ exp (L^2)) (hs : ∀ i, Net A (rad r i) d (S i)) (hj : j ≤ i+1) :
    μ.real {ω | ¬Good (X ω) (S i) (S j) (3*rad r i) (scale L i)} ≤
      2*exp (-L^2*d)*(1/2:ℝ)^i := by
  have h₁ := card_at hr hl (hs i)
  have h₂ := card_at hr hl (hs j)
  have hj' : (j:ℝ) ≤ i+1 := by exact_mod_cast hj
  have h₃ := h₂.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add_right hj' (L^2)) (Nat.cast_nonneg d)))
  have hv := pair_bound h (hs i).inside (hs j).inside
    (show 0 < 3*rad r i from mul_pos (by norm_num) (rad_pos hr i))
    (show 0 ≤ scale L i by unfold scale; linarith only [hL,Nat.cast_nonneg (α := ℝ) i])
  refine hv.trans ((mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₃ (by positivity))
    (by positivity) (exp_pos _).le).trans ?_)
  have he : exp (-(i:ℝ)) ≤ (1/2:ℝ)^i := by
    rw [show -(i:ℝ) = i*(-1:ℝ) by ring,exp_nat_mul]
    apply pow_le_pow_left₀ (exp_pos _).le
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  have ha := exp_le_exp.mpr (expense hd hL i)
  rw [exp_add,exp_add,sub_eq_add_neg,exp_add] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left he (exp_pos (-L^2*d)).le]

theorem failure (hd : 0 < d) (h : Tails X A μ d) (hr : 0 < r) (hL : 1 ≤ L)
    (hl : 3/r ≤ exp (L^2)) (hs : ∀ i, Net A (rad r i) d (S i)) :
    μ.real {ω | ¬Checks S (X ω) r L} ≤ 6*exp (-L^2*d) := by
  let B := fun i => {ω | ¬Good (X ω) (S i) (S (i+1)) (3*rad r i) (scale L i)}
  let C := {ω | ¬Good (X ω) (S 0) (S 0) (3*rad r 0) (scale L 0)}
  have ht : {ω | ¬Checks S (X ω) r L} ⊆ C ∪ ⋃ i, B i := by
    intro ω hω
    by_cases hc : ω ∈ C
    · exact Or.inl hc
    apply Or.inr
    by_contra hg
    exact hω ⟨not_not.mp hc,fun i => not_not.mp (fun hi => hg (Set.mem_iUnion.mpr ⟨i,hi⟩))⟩
  have hc : μ.real C ≤ 2*exp (-L^2*d) := by
    simpa only [pow_zero,mul_one] using one_level hd h hr hL hl hs (i := 0) (j := 0) (by decide)
  have hb := union_bound (μ := μ) B (2*exp (-L^2*d)) (by positivity)
    (fun i => one_level hd h hr hL hl hs (i := i) le_rfl)
  refine (measureReal_mono ht (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith only [hc,hb]

end Cover
end Lloyd.Joint
#print axioms Lloyd.Joint.Cover.failure
