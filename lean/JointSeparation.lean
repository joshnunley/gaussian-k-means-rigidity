import JointCharge
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N : ℕ}

/-- Squared distance at a single level and through a prefix. -/
def sepStep (R : ℕ → ι → E) (i j : ι) (n : ℕ) := ‖R n i - R n j‖^2
def sep (R : ℕ → ι → E) (i j : ι) (n : ℕ) :=
  mass R i n + mass R j n - 2 * gram R n i j

theorem sep_step (R : ℕ → ι → E) (i j : ι) (n : ℕ) :
    sep R i j (n+1) - sep R i j n = sepStep R i j n := by
  unfold sep sepStep
  rw [norm_sub_sq_real]
  linarith only [mass_step R i n,mass_step R j n,gram_step R n i j]

theorem sep_mono (R : ℕ → ι → E) (i j : ι) : Monotone (sep R i j) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (by rw [sep_step];exact sq_nonneg _)

theorem sep_zero (R : ℕ → ι → E) (i j : ι) : sep R i j 0 = 0 := by
  simp [sep,mass_zero,gram_zero]

theorem sep_nn (R : ℕ → ι → E) (i j : ι) (n : ℕ) : 0 ≤ sep R i j n :=
  (sep_zero R i j).symm.le.trans (sep_mono R i j (Nat.zero_le n))

omit [InnerProductSpace ℝ E] in
theorem sepStep_le (R : ℕ → ι → E) (i j : ι) (n : ℕ) :
    sepStep R i j n ≤ 2*(‖R n i‖^2 + ‖R n j‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (R n i) (R n j)) 2
  unfold sepStep
  linarith only [h,sq_nonneg (‖R n i‖ - ‖R n j‖)]

omit [InnerProductSpace ℝ E] in
theorem noisy_sq (v w x y : E) {c : ℝ} (hc : ‖v-x‖^2 + ‖w-y‖^2 ≤ c) :
    ‖x-y‖^2 ≤ ‖v-w‖^2 + 2*c + 4*‖v-w‖*√c := by
  have hn : 0 ≤ c := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans hc
  have hu : (‖v-x‖+‖w-y‖)^2 ≤ 2*c := by
    linarith only [hc,sq_nonneg (‖v-x‖-‖w-y‖)]
  have he : ‖v-x‖+‖w-y‖ ≤ 2*√c := by
    nlinarith only [hu,hn,sq_sqrt hn,sqrt_nonneg c]
  have h : ‖x-y‖ ≤ ‖v-w‖+(‖v-x‖+‖w-y‖) := by
    have h' := dist_triangle x v y
    have h'' := dist_triangle v w y
    simp only [dist_eq_norm] at h' h''
    rw [norm_sub_rev x v] at h'
    linarith only [h',h'']
  linarith only [hu,pow_le_pow_left₀ (norm_nonneg _) h 2,
    mul_le_mul_of_nonneg_left he (norm_nonneg (v-w))]

end Lloyd.Joint
#print axioms Lloyd.Joint.noisy_sq
