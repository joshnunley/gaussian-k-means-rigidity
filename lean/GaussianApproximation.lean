import GaussianAmbient

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Gauss

variable {E : Type*} [NormedAddCommGroup E] 

def soft (S : Set E) (t : ℝ) (x : E) := kernel x * Real.exp (-(t*infDist x S))
theorem soft_cont (S : Set E) (t : ℝ) : Continuous (soft S t) := by
  unfold soft kernel
  exact (by fun_prop : Continuous (fun x : E => Real.exp (-(1/2)*‖x‖^2))).mul
    (continuous_const.mul (continuous_infDist_pt S)).neg.rexp

theorem soft_pos (S : Set E) (t : ℝ) (x : E) : 0 < soft S t x :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem soft_le (S : Set E) {t : ℝ} (ht : 0 ≤ t) (x : E) : soft S t x ≤ kernel x :=
  mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht infDist_nonneg)))

variable [InnerProductSpace ℝ E]

theorem midpoint_cost (x y : E) :
    ‖half x y‖^2 + ‖x-y‖^2/4 = (‖x‖^2+‖y‖^2)/2 := by
  rw [half,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    mul_pow,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem midpoint_distance (x y u v : E) :
    2*dist (half x y) (half u v) ≤ dist x u + dist y v := by
  rw [dist_eq_norm,half,half,← smul_sub,add_sub_add_comm,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),dist_eq_norm,dist_eq_norm]
  linarith only [norm_add_le (x-u) (y-v)]

variable [FiniteDimensional ℝ E] {A B C : Set E} {r : ℝ}

def Between (A B C : Set E) := ∀ x ∈ A, ∀ y ∈ B, half x y ∈ C

theorem distance_penalty (hA : IsClosed A) (hB : IsClosed B)
    (a : A.Nonempty) (b : B.Nonempty) (h : Between A B C)
    (hr : 0 ≤ r) (hsep : ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y)
    (x y : E) (t : ℝ) (ht : 0 ≤ t) :
    2*t*infDist (half x y) C + r^2/4 ≤
      (t+r/2)*(infDist x A+infDist y B) + ‖x-y‖^2/4 := by
  obtain ⟨u,hu,hx⟩ := hA.exists_infDist_eq_dist a x
  obtain ⟨v,hv,hy⟩ := hB.exists_infDist_eq_dist b y
  have h₁ : 2*infDist (half x y) C ≤ dist x u + dist y v := by
    linarith only [midpoint_distance x y u v,infDist_le_dist_of_mem (x:=half x y) (h u hu v hv)]
  have h₂ : r ≤ dist x u + dist y v + ‖x-y‖ := by
    have hm := dist_triangle u x v
    rw [dist_comm u x] at hm
    have hn := dist_triangle x y v
    rw [dist_eq_norm x y] at hn
    linarith only [hsep u hu v hv, hm,hn]
  rw [hx,hy]
  linarith only [mul_le_mul_of_nonneg_left h₁ ht, mul_le_mul_of_nonneg_left h₂ hr,
    sq_nonneg (‖x-y‖-r)]

variable [MeasurableSpace E] [BorelSpace E]

/-- The unnormalized Gaussian mass. Scaling by total mass cancels
from the comparison and its equality case. -/
def amount (S : Set E) := ∫ x in S, kernel x

theorem soft_limit (hA : IsClosed A) (a : A.Nonempty) (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => ∫ x, soft A (n+r) x) atTop (𝓝 (amount A)) := by
  rw [amount,← integral_indicator hA.measurableSet]
  refine tendsto_integral_of_dominated_convergence kernel
    (fun _ => (soft_cont A _).aestronglyMeasurable) kernel_int
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (soft_pos _ _ _).le]
    exact soft_le A (by positivity) _
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx, soft, infDist_zero_of_mem hx, mul_zero, neg_zero,
      Real.exp_zero,mul_one]
    exact tendsto_const_nhds
  rw [indicator_of_notMem hx]
  have hp : 0 < infDist x A := (hA.notMem_iff_infDist_pos a).mp hx
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr) tendsto_natCast_atTop_atTop
  have hs := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.atTop_mul_const hp)).const_mul (kernel x)
  rw [mul_zero] at hs
  exact hs

end Lloyd.Gauss
#print axioms Lloyd.Gauss.distance_penalty
#print axioms Lloyd.Gauss.soft_limit
