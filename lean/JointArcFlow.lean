import JointArcGrowth
import JointKernelOrder
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}

variable {p : ℝ}

def flow (N : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, p => step N 0 * p
  | i+2, p => flow N (i+1) p +
      scale N i * (K (flow N (i+1) p) - K (flow N i p))

theorem flow_step (N i : ℕ) (p : ℝ) :
    flow N (i+2) p - flow N (i+1) p =
      scale N i * (K (flow N (i+1) p) - K (flow N i p)) := by
  rw [flow,add_sub_cancel_left]

theorem flow_zero (N i : ℕ) : flow N i 0 = 0 := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [flow]
  | more k h₀ h₁ => rw [flow,h₀,h₁,sub_self,mul_zero,add_zero]

theorem scale_nonneg (N i : ℕ) : 0 ≤ scale N i := by
  rcases lt_or_ge i N with hi|hi
  · exact scale_nn hi
  rw [scale_stop (by omega : N ≤ i+1)]

theorem flow_mono (hp : 0 ≤ p) (N : ℕ) : Monotone (fun i => flow N i p) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact mul_nonneg (step_nn _ _) hp
  | succ k ih =>
    apply sub_nonneg.mp
    rw [flow_step]
    apply mul_nonneg (scale_nonneg _ _)
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (arcsin_le_arcsin ih) scaleK_pos.le)

theorem flow_diag (hN : 0 < N) (i : ℕ) : flow N i 1 = level N i := by
  induction i using Nat.twoStepInduction with
  | zero => exact (start hN).symm
  | one => rw [flow,step,start hN,sub_zero,mul_one]
  | more k h₀ h₁ =>
    rw [flow,h₀,h₁]
    change level N (k+1) + scale N k * feature N k = _
    rcases lt_or_ge k N with hi|hi
    · rw [scale_step hi,step,add_sub_cancel]
    rw [scale_stop (by omega : N ≤ k+1),zero_mul,add_zero,
      stop (by omega : N ≤ k+1),stop (by omega : N ≤ k+2)]

variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ}

def run (N : ℕ) (P : ι → ι → ℝ) (i : ℕ) (a b : ι) := flow N i (P a b)

omit [Fintype ι] in
theorem run_sym (hp : Sym P) (N i : ℕ) : Sym (run N P i) := by
  intro a b
  unfold run
  rw [hp a b]

omit [Fintype ι] in
theorem run_diag (hp : UnitData P) (hN : 0 < N) (i : ℕ) (a : ι) :
    run N P i a a = level N i := by
  rw [run,hp.diag,flow_diag hN]

theorem psd_times {r : ℝ} (hr : 0 ≤ r) (hp : PSD P) :
    PSD (fun i j => r * P i j) := by
  intro v
  have h := mul_nonneg hr (hp v)
  simpa only [bil,mul_sum,mul_comm,mul_assoc,mul_left_comm] using h

theorem run_pos (hp : UnitData P) (hs : PSD P) (hN : 0 < N) (i : ℕ) :
    PSD (run N P i) ∧ PSD (fun a b => run N P (i+1) a b - run N P i a b) := by
  induction i with
  | zero =>
    refine ⟨fun v => by simp [bil,run,flow],?_⟩
    simp only [run,flow,sub_zero]
    exact psd_times (step_nn _ _) hs
  | succ k ih =>
    refine ⟨ih.1.up ih.2,?_⟩
    have he := kernel_order (run_sym hp.sym N k) (run_sym hp.sym N (k+1))
      ih.1 ih.2 (fun a => by rw [run_diag hp hN]; exact level_le _ _)
    simp only [run,flow_step]
    exact psd_times (scale_nonneg N k) he

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.run_pos
