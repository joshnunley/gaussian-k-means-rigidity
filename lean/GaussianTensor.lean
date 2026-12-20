import GaussianProduct

open MeasureTheory Set
noncomputable section
namespace Lloyd.Gauss

def half {E : Type*} [Add E] [SMul ℝ E] (x y : E) : E := (1/2:ℝ) • (x+y)

theorem half_join {n : ℕ} (x y : Coord n) (t u : ℝ) :
    half (join t x) (join u y) = join ((t+u)/2) (half x y) := by
  funext i
  cases i using Fin.cases
  · simp only [half,join,Pi.smul_apply,Pi.add_apply,Fin.cons_zero,smul_eq_mul];ring
  · simp only [half,join,Pi.smul_apply,Pi.add_apply,Fin.cons_succ]

/-- Midpoint Prékopa–Leindler under a product Gaussian envelope. -/
theorem product_comparison {n : ℕ} {f g h : Coord n → ℝ}
    (hf : Small f) (hg : Small g) (hh : Small h)
    (he : ∀ x y, f x * g y ≤ h (half x y)^2) :
    (∫ x, f x) * (∫ y, g y) ≤ (∫ z, h z)^2 := by
  induction n with
  | zero =>
    have ht (x y z : Coord 0) : f x * g y ≤ h z ^ 2 := by
      rw [Subsingleton.elim z (half x y)]
      exact he x y
    rw [integral_unique,integral_unique,integral_unique]
    simp only [smul_eq_mul,mul_pow]
    rw [mul_mul_mul_comm,← sq]
    exact mul_le_mul_of_nonneg_left (ht _ _ _) (sq_nonneg _)
  | succ n ih =>
    rw [hf.factor,hg.factor,hh.factor]
    apply line_comparison hf.line hg.line hh.line
    intro t u
    apply ih (hf.row_small t) (hg.row_small u) (hh.row_small _)
    intro x y
    have ht := he (join t x) (join u y)
    rw [half_join] at ht
    exact ht

end Lloyd.Gauss
#print axioms Lloyd.Gauss.product_comparison
