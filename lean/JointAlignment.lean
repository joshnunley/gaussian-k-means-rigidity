import JointCeiling

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N : ℕ} {t : ℝ}

theorem pairing_error (x y u v : E) :
    |⟪x,y⟫ - ⟪u,v⟫| ≤ ‖x-u‖*‖y‖ + ‖u‖*‖y-v‖ := by
  have he : ⟪x,y⟫ - ⟪u,v⟫ = ⟪x-u,y⟫ + ⟪u,y-v⟫ := by
    rw [inner_sub_left,inner_sub_right];ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

theorem cs_total {x y : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∑ n ∈ range N, x n ^ 2 ≤ a^2)
    (hy : ∑ n ∈ range N, y n ^ 2 ≤ b^2) :
    ∑ n ∈ range N, x n * y n ≤ a*b := by
  have he := (sum_mul_sq_le_sq_mul_sq (range N) x y).trans
    (mul_le_mul hx hy (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at he
  have hp := mul_nonneg ha hb
  nlinarith

namespace Blocks
variable (a : Blocks R S N)
include a

theorem residual_step (i j : ι) {n : ℕ} (hn : n < N) :
    residual (gram R) i j n ≤
      mismatch R S i n * ‖R (n+1) j‖ + ‖target R S i n‖ * mismatch R S j n := by
  have he : prediction (gram R) i j n = ⟪target R S i n,target R S j n⟫ := by
    rw [target,target,real_inner_smul_left,real_inner_smul_right,a.kernel n hn]
    unfold prediction mass
    ring
  rw [residual,gram_step R (n+1),he]
  exact pairing_error _ _ _ _

theorem aligned_total (i : ι) (he : ∑ n ∈ range N, mismatch R S i n ^ 2 ≤ 1) :
    ∑ n ∈ range N, ‖target R S i n‖^2 ≤ (2:ℝ)^2 := by
  have step (n : ℕ) :
      ‖target R S i n‖^2 ≤ 2*‖R (n+1) i‖^2 + 2*mismatch R S i n ^ 2 := by
    have hs : ‖target R S i n‖ ≤ ‖R (n+1) i‖ + mismatch R S i n := by
      simpa only [mismatch,sub_sub_cancel] using
        norm_sub_le (R (n+1) i) (R (n+1) i - target R S i n)
    have ht := pow_le_pow_left₀ (norm_nonneg _) hs 2
    linarith only [ht,sq_nonneg (‖R (n+1) i‖ - mismatch R S i n)]
  have hs := sum_le_sum (s := range N) fun n _ => step n
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hs
  linarith only [hs,a.next_total i,he]

theorem small_mismatch (i : ι) (he : M - gain R S N i ≤ D 0*t^2/2) :
    ∑ n ∈ range N, mismatch R S i n ^ 2 ≤ t^2 := by
  apply le_of_mul_le_mul_left _ D_zero_pos
  linarith only [a.mismatch_cost i,he]

theorem small_initial (ht : 0 ≤ t) (i : ι) (he : M - gain R S N i ≤ D 0*t^2/2) :
    ‖R 0 i‖ ≤ t := by
  apply (sq_le_sq₀ (norm_nonneg _) ht).mp
  apply le_of_mul_le_mul_left _ D_zero_pos
  linarith only [a.first_cost i,he]

theorem small_loss (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : ∀ i, M - gain R S N i ≤ D 0*t^2/2) (i j : ι) :
    loss (gram R) N i j ≤ 4*t := by
  have hi := a.small_mismatch i (he i)
  have hj := a.small_mismatch j (he j)
  have hx := a.aligned_total i (hi.trans (pow_le_one₀ ht ht'))
  have h₁ := cs_total (x := mismatch R S i) (y := fun n => ‖R (n+1) j‖)
    ht zero_le_one hi (by simpa only [one_pow] using a.next_total j)
  have h₂ := cs_total (x := fun n => ‖target R S i n‖) (y := mismatch R S j)
    (by norm_num : (0:ℝ) ≤ 2) ht hx hj
  have hs := sum_le_sum (s := range N) fun n hn => a.residual_step i j (mem_range.mp hn)
  rw [sum_add_distrib] at hs
  have hz : jump (entry (gram R) i j) 0 ≤ t := by
    unfold jump entry
    rw [gram_step]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (a.small_initial ht i (he i)) ((a.small_initial ht j (he j)).trans ht')
        (norm_nonneg _) ht).trans (mul_one t).le)
  unfold loss
  linarith only [hs,hz,h₁,h₂]

theorem small_mesh {h : ℝ} (hh : 0 ≤ h)
    (he : ∀ i, M - gain R S N i ≤ D 0*h^3/64)
    (n : ℕ) (hn : n < N) (i : ι) :
    gram R (n+1) i i - gram R n i i ≤ h := by
  change mass R i (n+1) - mass R i n ≤ h
  rw [mass_step]
  have hm := a.mesh_cost i hn
  unfold granularity at hm
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) hh (by decide : 3 ≠ 0)).mp
  apply le_of_mul_le_mul_left _ D_zero_pos
  linarith only [hm,he i]

end Blocks
end Lloyd.Joint
#print axioms Lloyd.Joint.Blocks.small_loss
#print axioms Lloyd.Joint.Blocks.small_mesh
