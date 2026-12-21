import JointChiConvex
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {P Q : ι → ι → ℝ}

def pairing (P Q : ι → ι → ℝ) := ∑ i, ∑ j, P i j * Q i j

def Xi (w : ι → ℝ) (P : ι → ι → ℝ) := ∑ i, ∑ j, w i * w j * chi (P i j)

def grad (w : ι → ℝ) (P : ι → ι → ℝ) (i j : ι) := w i * w j * K (P i j)

def theta (w : ι → ℝ) (P : ι → ι → ℝ) := pairing P (grad w P) - Xi w P

def cost (w : ι → ℝ) (Q P : ι → ι → ℝ) := Xi w P - pairing P (grad w Q)

theorem cost_self (w : ι → ℝ) (P : ι → ι → ℝ) : cost w P P = -theta w P := by
  unfold cost theta;ring

theorem cost_sub (w : ι → ℝ) (P Q : ι → ι → ℝ) :
    cost w Q P + theta w Q = ∑ i, ∑ j, w i * w j *
      (chi (P i j) - (chi (Q i j) + K (Q i j) * (P i j-Q i j))) := by
  unfold cost theta Xi pairing grad
  simp only [←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  ring

/-- Convexity is entrywise. The tangent point need not be a Gram. -/
theorem cost_support (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, |P i j| ≤ 1)
    (hq : ∀ i j, |Q i j| ≤ 1) : -theta w Q ≤ cost w Q P := by
  rw [neg_le_iff_add_nonneg,cost_sub]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw i) (hw j)) (sub_nonneg.mpr (chi_support (hq i j) (hp i j)))

theorem cost_window (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, |P i j| ≤ 1)
    (hq : ∀ i j, |Q i j| ≤ 1) {η : ℝ} (he : ∀ i j, |P i j-Q i j| ≤ η) :
    cost w Q P + theta w Q ≤ (∑ i, w i)^2 * (2*η) := by
  rw [cost_sub,sq,sum_mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i) (hw j))
  have h₁ := (chi_lip (hq i j) (hp i j)).trans (he i j)
  have h₂ : |K (Q i j) * (P i j-Q i j)| ≤ η := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (K_bound (hq i j))).trans (he i j)
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

theorem gradient_increases (w : ι → ℝ) (hs : Sym P) (ht : Sym Q) (hp : PSD P)
    (hd : PSD (fun i j => Q i j-P i j)) (hu : ∀ i, Q i i ≤ 1) :
    PSD (fun i j => grad w Q i j-grad w P i j) := by
  intro c
  have h := kernel_order hs ht hp hd hu (fun i => w i*c i)
  apply le_trans h
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold grad;ring)

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.cost_support
#print axioms Lloyd.Joint.Trial.cost_window
#print axioms Lloyd.Joint.Trial.gradient_increases
