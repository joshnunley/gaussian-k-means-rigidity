import GaussianApproximation

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A B C : Set E} {r : ℝ}

theorem amount_nonneg (A : Set E) : 0 ≤ amount A :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

theorem amount_pos (hp : 0 < amount A) : A.Nonempty := by
  by_contra! ha
  rw [ha,amount,setIntegral_empty] at hp
  exact lt_irrefl _ hp

theorem separated_approx (hA : IsClosed A) (hB : IsClosed B)
    (a : A.Nonempty) (b : B.Nonempty) (h : Between A B C)
    (hr : 0 ≤ r) (hsep : ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, soft A (t+r/2) x) * (∫ y, soft B (t+r/2) y) ≤
      (Real.exp (-(r^2/8)) * (∫ z, soft C t z))^2 := by
  rw [← integral_const_mul (Real.exp (-(r^2/8))) (soft C t)]
  have ht' : 0 ≤ t+r/2 := by positivity
  refine comparison (soft_cont A _) (soft_cont B _) (continuous_const.mul (soft_cont C t))
    (soft_pos _ _) (soft_pos _ _) (fun x => mul_pos (Real.exp_pos _) (soft_pos C t x))
    (soft_le _ ht') (soft_le _ ht') (fun x => ?_) (fun x y => ?_)
  · exact (mul_le_of_le_one_left (soft_pos C t x).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans (soft_le C ht _)
  have hd := distance_penalty hA hB a b h hr hsep x y t ht
  rw [sq (Real.exp _ * _)]
  simp only [soft,kernel,← Real.exp_add,Real.exp_le_exp]
  linarith only [hd,midpoint_cost x y]

/-- Gaussian midpoint comparison with a quantitative gain on separated
closed sets. Closedness replaces any boundary-regularity assumption. -/
theorem separated (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (h : Between A B C) (hr : 0 ≤ r) (hsep : ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y) :
    amount A * amount B ≤ (Real.exp (-(r^2/8))*amount C)^2 := by
  by_cases ha : 0 < amount A
  case neg => exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp ha) (amount_nonneg B)) (sq_nonneg _)
  by_cases hb : 0 < amount B
  case neg => exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp hb)) (sq_nonneg _)
  have a := amount_pos ha
  have b := amount_pos hb
  have c : C.Nonempty := ⟨_,h _ a.choose_spec _ b.choose_spec⟩
  have hl := soft_limit hC c (le_refl (0:ℝ))
  simp only [add_zero] at hl
  exact le_of_tendsto_of_tendsto
    ((soft_limit hA a (div_nonneg hr (by norm_num))).mul (soft_limit hB b (div_nonneg hr (by norm_num))))
    ((hl.const_mul _).pow 2)
    (Eventually.of_forall fun n => separated_approx hA hB a b h hr hsep (Nat.cast_nonneg n))

theorem midpoint (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (h : Between A B C) : amount A * amount B ≤ amount C ^ 2 := by
  simpa using separated hA hB hC h (le_refl (0:ℝ)) (fun _ _ _ _ => dist_nonneg)

theorem strict_midpoint (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (h : Between A B C) (pa : 0 < amount A) (pb : 0 < amount B)
    (hr : 0 < r) (hs : ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y) :
    amount A * amount B < amount C ^ 2 := by
  have hp : 0 < amount C := lt_of_le_of_ne (amount_nonneg _) (by
    intro he
    have ht := midpoint hA hB hC h
    rw [← he,zero_pow (by decide : 2 ≠ 0)] at ht
    exact not_lt.mpr ht (mul_pos pa pb))
  refine lt_of_le_of_lt (separated hA hB hC h hr.le hs) ?_
  have ht : Real.exp (-(r^2/8)) < 1 := Real.exp_lt_one_iff.mpr (by simp only [neg_lt_zero]; positivity)
  exact pow_lt_pow_left₀ (mul_lt_of_lt_one_left hp ht) (mul_pos (Real.exp_pos _) hp).le (by decide)

end Lloyd.Gauss
#print axioms Lloyd.Gauss.midpoint
#print axioms Lloyd.Gauss.strict_midpoint
