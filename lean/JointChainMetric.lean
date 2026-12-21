import JointChainCut
open Finset
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem sq_triangle (x y z : E) :
    ‖x-z‖^2 ≤ 2*(‖x-y‖^2+‖y-z‖^2) := by
  have h := dist_triangle x y z
  simp only [dist_eq_norm] at h
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖x-y‖-‖y-z‖)]

theorem sep_self (R : ℕ → ι → E) (i : ι) (n : ℕ) : sep R i i n = 0 := by
  unfold sep mass;ring

theorem sep_symm (R : ℕ → ι → E) (i j : ι) (n : ℕ) :
    sep R i j n = sep R j i n := by
  have h := stepSum R i j (Nat.zero_le n)
  have h' := stepSum R j i (Nat.zero_le n)
  rw [sep_zero,sub_zero] at h h'
  rw [←h,←h']
  exact sum_congr rfl fun k _ => by rw [sepStep,sepStep,norm_sub_rev]

theorem sep_triangle (R : ℕ → ι → E) (i j k : ι) (n : ℕ) :
    sep R i k n ≤ 2*(sep R i j n + sep R j k n) := by
  have h := sum_le_sum (s := Ico 0 n) fun m _ =>
    show sepStep R i k m ≤ 2*(sepStep R i j m + sepStep R j k m) from
      sq_triangle _ _ _
  simpa only [←mul_sum,sum_add_distrib,stepSum R _ _ (Nat.zero_le n),
    sep_zero,sub_zero] using h

/-- A mass increment on a whole interval transfers between columns,
with an error bounded by the final projected separation. -/
theorem mass_transfer (R : ℕ → ι → E) (i j : ι) {l n : ℕ} (hl : l ≤ n) :
    mass R i n - mass R i l ≤ 2*(sep R i j n + (mass R j n - mass R j l)) := by
  have h := sum_le_sum (s := Ico l n) fun m _ => show
      mass R i (m+1) - mass R i m ≤ 2*(sepStep R i j m + (mass R j (m+1)-mass R j m)) by
    rw [mass_step,mass_step,sepStep]
    simpa only [sub_zero] using sq_triangle (R m i) (R m j) 0
  rw [sum_Ico_sub _ hl,←mul_sum,sum_add_distrib,stepSum R i j hl,sum_Ico_sub _ hl] at h
  linarith only [h,sep_nn R i j l]

theorem mass_step_gap (R : ℕ → ι → E) (i j : ι) {n : ℕ}
    (hi : mass R i n ≤ 1) (hj : mass R j n ≤ 1) :
    (mass R i n - mass R j n)^2 ≤ 4 * sep R i j n := by
  have h := sum_mul_sq_le_sq_mul_sq (Ico 0 n)
    (fun m => ‖R m i-R m j‖) (fun m => ‖R m i‖ + ‖R m j‖)
  have H (x y : ι) : mass R x n - mass R y n ≤
      ∑ m ∈ Ico 0 n, ‖R m x-R m y‖ * (‖R m x‖+‖R m y‖) := by
    have hb := sum_le_sum (s := Ico 0 n) fun m _ => show
        (mass R x (m+1)-mass R x m) - (mass R y (m+1)-mass R y m) ≤
          ‖R m x-R m y‖ * (‖R m x‖+‖R m y‖) by
      rw [mass_step,mass_step]
      linarith only [mul_le_mul_of_nonneg_right (norm_sub_norm_le (R m x) (R m y))
        (add_nonneg (norm_nonneg (R m x)) (norm_nonneg (R m y)))]
    rw [sum_sub_distrib,sum_Ico_sub _ (Nat.zero_le n),sum_Ico_sub _ (Nat.zero_le n),
      mass_zero,mass_zero,sub_zero,sub_zero] at hb
    exact hb
  have hb := sum_le_sum (s := Ico 0 n) fun m _ => show
      (‖R m i‖+‖R m j‖)^2 ≤ 2*((mass R i (m+1)-mass R i m)+(mass R j (m+1)-mass R j m)) by
    rw [mass_step,mass_step]
    linarith only [sq_nonneg (‖R m i‖-‖R m j‖)]
  rw [←mul_sum,sum_add_distrib,sum_Ico_sub _ (Nat.zero_le n),sum_Ico_sub _ (Nat.zero_le n),
    mass_zero,mass_zero,sub_zero,sub_zero] at hb
  have he := H j i
  simp_rw [norm_sub_rev (R _ j) (R _ i),add_comm ‖R _ j‖ ‖R _ i‖] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith only [he],H i j⟩) 2
  rw [sq_abs] at hh
  have ht := stepSum R i j (Nat.zero_le n)
  rw [sep_zero,sub_zero] at ht
  unfold sepStep at ht
  rw [ht] at h
  linarith only [hh,h,mul_le_mul_of_nonneg_left (show
      (∑ m ∈ Ico 0 n, (‖R m i‖+‖R m j‖)^2) ≤ 4 by linarith only [hi,hj,hb]) (sep_nn R i j n)]

end Lloyd.Joint
#print axioms Lloyd.Joint.mass_transfer
#print axioms Lloyd.Joint.mass_step_gap
