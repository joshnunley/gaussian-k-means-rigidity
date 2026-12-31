import JointSpread
/-! The weighted energy estimate for the difference of two labels. -/
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R S : ℕ → ι → E} {N : ℕ} {h X : ℝ}

/-- Squared distance of two prefixes. -/
def gap (R : ℕ → ι → E) (i j : ι) (n : ℕ) : ℝ := gram R n i i+gram R n j j-2*gram R n i j

theorem gap_zero (R : ℕ → ι → E) (i j : ι) : gap R i j 0 = 0 := by simp [gap,gram_zero]

theorem gap_step (R : ℕ → ι → E) (i j : ι) (n : ℕ) : gap R i j (n+1)-gap R i j n = ‖R n i-R n j‖^2 := by
  have h₁ := gram_step R n i i
  have h₂ := gram_step R n j j
  have h₃ := gram_step R n i j
  rw [real_inner_self_eq_norm_sq] at h₁ h₂
  rw [norm_sub_sq_real,gap,gap]; linarith

theorem gap_mono (R : ℕ → ι → E) (i j : ι) : Monotone (gap R i j) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (by rw [gap_step]; exact sq_nonneg _)

theorem gap_nn (R : ℕ → ι → E) (i j : ι) (n : ℕ) : 0 ≤ gap R i j n :=
  (gap_zero R i j).symm.le.trans (gap_mono R i j (Nat.zero_le n))

/-- The error on the diagonal. -/
def fray (R : ℕ → ι → E) (h : ℝ) (i : ι) (n : ℕ) : ℝ :=
  3*√h*(√(1-mass R i n)-√(1-mass R i (n+1)))

theorem inner_half (u v : E) : max ⟪u,v⟫ 0 ≤ (‖u‖^2+‖v‖^2)/2 := by
  refine max_le ?_ (by positivity)
  have := sq_nonneg ‖u-v‖
  rw [norm_sub_sq_real] at this; linarith

theorem fray_nn (R : ℕ → ι → E) (h : ℝ) (i : ι) (n : ℕ) : 0 ≤ fray R h i n := by
  have : √(1-mass R i (n+1)) ≤ √(1-mass R i n) :=
    sqrt_le_sqrt (sub_le_sub_left (mass_mono R i (Nat.le_succ n)) 1)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr this)

namespace Blocks
variable (a : Blocks R S N)
include a

theorem self_step (i : ι) {n : ℕ} (hn : n < N) (hh : ‖R n i‖^2 ≤ h) :
    ‖R n i‖^2-fray R h i n ≤ ‖target R S i n‖^2 := by
  rw [←mass_step] at hh
  have h₁ := self_loss (mass_nn R i n) (mass_mono R i (Nat.le_succ n)) (a.mass_le i _) hh
  rw [target,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,a.energy i hn,←mass_step]
  unfold fray; linarith

theorem fray_total (i : ι) : ∑ n ∈ range N, fray R h i n = 3*√h := by
  have h₁ := sum_range_sub' (fun n => √(1-mass R i n)) N
  simp only [fray,←mul_sum]
  rw [h₁,mass_zero,a.unit]; simp

variable [Fintype ι]

theorem apart_step (i j : ι) {n : ℕ} (hn : n < N) (hi : ‖R n i‖^2 ≤ h) (hj : ‖R n j‖^2 ≤ h) :
    apart (R n i) (R n j)+2*(1-damping (gram R) i j n)*max ⟪R n i,R n j⟫ 0 ≤
      apart (target R S i n) (target R S j n)+fray R h i n+fray R h j n := by
  have hp := a.path
  have h₁ : max ⟪target R S i n,target R S j n⟫ 0 ≤ damping (gram R) i j n*max ⟪R n i,R n j⟫ 0 := by
    have hd : 0 ≤ damping (gram R) i j n := (hp.law i j n).1
    have e : ⟪target R S i n,target R S j n⟫ = weight (gram R (n+1) i i)*weight (gram R (n+1) j j)*
        (K (gram R (n+1) i j)-K (gram R n i j)) := by
      rw [target,target,real_inner_smul_left,real_inner_smul_right,a.kernel n hn,mass,mass]; ring
    refine max_le ?_ (mul_nonneg hd (le_max_right _ _))
    rw [e,←gram_step]
    rcases le_total (gram R n i j) (gram R (n+1) i j) with hc|hc
    · rw [max_eq_left (sub_nonneg.mpr hc)]
      refine (le_abs_self _).trans ((scaled_secant (hp.nonneg _ _) (hp.upper _ _) (hp.upper _ _)
        (le_max_left _ _) (le_max_right _ _) (max_le (hp.bound n i j) (hp.bound _ i j)) (hp.radii n i j)).trans_eq ?_)
      rw [abs_of_nonneg (sub_nonneg.mpr hc)]; rfl
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (weight_nn _) (weight_nn _))
        (sub_nonpos.mpr (K_monotone hc))).trans (mul_nonneg hd (le_max_right _ _))
  have h₂ := a.self_step i hn hi
  have h₃ := a.self_step j hn hj
  unfold apart
  linarith

theorem damp_nn (i j : ι) (n : ℕ) : 0 ≤ 1-damping (gram R) i j n :=
  sub_nonneg.mpr (ratio_gap (a.path.nonneg _ _) (a.path.upper _ _) ((abs_nonneg _).trans (le_max_left _ _))
    (max_le (a.path.bound _ _ _) (a.path.bound _ _ _)) (a.path.radii n i j) (a.path.law i j n)).1

theorem damp_linear (i j : ι) (n : ℕ) : radius (entry (gram R) i j) n*(gram R (n+1) i i+gram R (n+1) j j-
    2*radius (entry (gram R) i j) n) ≤ 4*(1-damping (gram R) i j n) :=
  ratio_linear (a.path.nonneg _ _) (a.path.upper _ _) (a.path.nonneg _ _) (a.path.upper _ _)
    ((abs_nonneg _).trans (le_max_left _ _)) (max_le (a.path.bound _ _ _) (a.path.bound _ _ _))
    (a.path.radii n i j) (a.path.law i j n)

theorem energy_step (i j : ι) {n : ℕ} (hn : n < N) (hm : ∀ k l, ‖R k l‖^2 ≤ h) (hX : 0 ≤ X) (hX' : X ≤ 1) :
    (room X (gram R n i j)^2-room X (gram R (n+1) i j)^2)*gap R i j (n+1) ≤
      8*room X (gram R (n+1) i j)*(apart (R (n+1) i) (R (n+1) j)-apart (R n i) (R n j))+
      1/2*(room X (gram R (n+1) i j)^2*apart (R (n+1) i) (R (n+1) j))+
      136*(mismatch R S i n+mismatch R S j n)^2+8*(fray R h i n+fray R h j n)+
      24*max ⟪R n i,R n j⟫ 0^2 := by
  have hp := a.path
  have h₁ := room_drop (X := X) (hp.bound n i j) (hp.bound (n+1) i j)
    (show gram R (n+1) i i+gram R (n+1) j j ≤ 2 by linarith [hp.upper (n+1) i,hp.upper (n+1) j])
    (gap_nn R i j (n+1)) (a.damp_nn i j n) hX hX' (a.damp_linear i j n)
  rw [gram_step] at h₁
  have h₂ := a.apart_step i j hn (hm n i) (hm n j)
  have h₃ := apart_move (R (n+1) i) (R (n+1) j) (target R S i n) (target R S j n)
  let L := room X (gram R (n+1) i j)
  let u := apart (R (n+1) i) (R (n+1) j)
  let η := mismatch R S i n+mismatch R S j n
  let f := fray R h i n+fray R h j n
  have hL : 0 ≤ L := room_nn _ _
  have hL' : L ≤ 1 := room_le hX hX'
  have hf : 0 ≤ f := add_nonneg (fray_nn R h i n) (fray_nn R h j n)
  have hu : √u^2 = u := sq_sqrt (apart_nn _ _)
  change apart (target R S i n) (target R S j n) ≤ u+2*η*√u+η^2 at h₃
  have h₄ : 2*(1-damping (gram R) i j n)*max ⟪R n i,R n j⟫ 0 ≤ u-apart (R n i) (R n j)+2*η*√u+η^2+f := by
    simp only [f]; linarith
  have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hL)
  have h₆ : 16*(L*√u*η) ≤ 1/2*(L^2*u)+128*η^2 := by
    have : L^2*u = (L*√u)^2 := by rw [mul_pow,hu]
    rw [this]; nlinarith [sq_nonneg (L*√u-16*η)]
  have h₇ : L*η^2 ≤ 1*η^2 := mul_le_mul_of_nonneg_right hL' (sq_nonneg _)
  have h₈ : L*f ≤ 1*f := mul_le_mul_of_nonneg_right hL' hf
  change _ ≤ 16*_*_*L+_ at h₁
  change _ ≤ 8*L*(u-_)+1/2*(L^2*u)+136*η^2+8*f+_
  refine h₁.trans ?_
  linarith

/-- **Energy estimate.** As long as the entry of two labels has room to grow, their increments
nearly agree. -/
theorem near_energy (i j : ι) (hm : ∀ k l, ‖R k l‖^2 ≤ h) (hh : h ≤ 1) (hX : 0 ≤ X)
    (hX' : X ≤ gram R N i j) :
    ∑ n ∈ range N, room X (gram R n i j)^2*‖R n i-R n j‖^2 ≤
      544*(∑ n ∈ range N, mismatch R S i n^2+∑ n ∈ range N, mismatch R S j n^2)+208*√h := by
  have hp := a.path
  have h₀ : 0 ≤ h := (sq_nonneg _).trans (hm 0 i)
  have hX₁ : X ≤ 1 := hX'.trans (abs_le.mp (hp.bound N i j)).2
  let r := fun n => room X (gram R n i j)
  let u := fun n => apart (R n i) (R n j)
  let W := ∑ n ∈ range N, r n^2*‖R n i-R n j‖^2
  have hr : r N = 0 := room_end hX hX'
  have hu : u N = 0 := by simp [u,apart,a.pad N le_rfl]
  have e₁ : W = ∑ n ∈ range N, (r n^2-r (n+1)^2)*gap R i j (n+1) := by
    have h₁ := sum_range_sub (fun n => r n^2*gap R i j n) N
    rw [hr,gap_zero] at h₁
    have h₂ : W = ∑ n ∈ range N, ((r n^2-r (n+1)^2)*gap R i j (n+1)+
        (r (n+1)^2*gap R i j (n+1)-r n^2*gap R i j n)) := by
      refine sum_congr rfl fun n _ => ?_
      rw [←gap_step]; ring
    rw [h₂,sum_add_distrib,h₁]; ring
  have h₁ := sum_le_sum (s := range N) fun n hn => a.energy_step i j (mem_range.mp hn) hm hX hX₁
  simp only [sum_add_distrib,←mul_sum] at h₁
  have hi := a.total i
  have hj := a.total j
  have hi' := a.next_total i
  have hj' := a.next_total j
  have h₂ : ∑ n ∈ range N, 8*r (n+1)*(u (n+1)-u n) ≤ 32*h := by
    have e : ∑ n ∈ range N, 8*r (n+1)*(u (n+1)-u n) =
        8*∑ n ∈ range N, ((r (n+2)*u (n+1)-r (n+1)*u n)+(r (n+1)-r (n+2))*u (n+1)) := by
      rw [mul_sum]; exact sum_congr rfl fun n _ => by ring
    have h₃ := sum_range_sub (fun n => r (n+1)*u n) N
    have h₄ : ∑ n ∈ range N, (r (n+1)-r (n+2))*u (n+1) ≤ ∑ n ∈ range N, 2*h*(‖R (n+1) i‖^2+‖R (n+1) j‖^2) := by
      refine sum_le_sum fun n _ => mul_le_mul ?_ (apart_le' _ _) (apart_nn _ _) (by positivity)
      refine (le_abs_self _).trans ((room_lip (abs_le.mp (hp.bound _ i j)).2 (abs_le.mp (hp.bound _ i j)).2).trans ?_)
      rw [abs_sub_comm,gram_step]
      have h₅ := abs_real_inner_le_norm (R (n+1) i) (R (n+1) j)
      have h₆ := hm (n+1) i
      have h₇ := hm (n+1) j
      nlinarith [sq_nonneg (‖R (n+1) i‖-‖R (n+1) j‖)]
    rw [←mul_sum,sum_add_distrib] at h₄
    rw [e,sum_add_distrib,h₃,hu,mul_zero,zero_sub]
    have h₅ : 0 ≤ r (0+1)*u 0 := mul_nonneg (room_nn _ _) (apart_nn _ _)
    have h₆ : 2*h*(∑ n ∈ range N, ‖R (n+1) i‖^2+∑ n ∈ range N, ‖R (n+1) j‖^2) ≤ 2*h*2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h₃ : ∑ n ∈ range N, r (n+1)^2*u (n+1) ≤ W := by
    have e := sum_range_sub (fun n => r n^2*u n) N
    rw [sum_sub_distrib,hu,mul_zero] at e
    have h₄ : 0 ≤ r 0^2*u 0 := mul_nonneg (sq_nonneg _) (apart_nn _ _)
    have h₅ : ∑ n ∈ range N, r n^2*u n ≤ W :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (apart_le _ _) (sq_nonneg _)
    linarith
  have h₄ : ∑ n ∈ range N, (mismatch R S i n+mismatch R S j n)^2 ≤
      2*(∑ n ∈ range N, mismatch R S i n^2+∑ n ∈ range N, mismatch R S j n^2) := by
    rw [←sum_add_distrib,mul_sum]
    exact sum_le_sum fun n _ => by nlinarith [sq_nonneg (mismatch R S i n-mismatch R S j n)]
  have h₅ : ∑ n ∈ range N, max ⟪R n i,R n j⟫ 0^2 ≤ h := by
    calc _ ≤ ∑ n ∈ range N, h*((‖R n i‖^2+‖R n j‖^2)/2) := by
          refine sum_le_sum fun n _ => ?_
          have h₆ := inner_half (R n i) (R n j)
          have h₇ : max ⟪R n i,R n j⟫ 0 ≤ h := h₆.trans (by linarith [hm n i,hm n j])
          rw [sq]; exact mul_le_mul h₇ h₆ (le_max_right _ _) h₀
      _ = h := by rw [←mul_sum,←sum_div,sum_add_distrib,hi,hj]; ring
  have h₆ : h ≤ √h := le_sqrt_of_sq_le (by nlinarith)
  rw [a.fray_total i,a.fray_total j] at h₁
  change _ ≤ ∑ n ∈ range N, 8*r (n+1)*(u (n+1)-u n)+1/2*∑ n ∈ range N, r (n+1)^2*u (n+1)+_+_+_ at h₁
  rw [←show W = _ from e₁] at h₁
  change W ≤ _
  linarith

end Blocks
end Lloyd.Joint
#print axioms Lloyd.Joint.Blocks.near_energy
