import JointArcBlocks
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ}

def circle (θ : ι → ℝ) (a b : ι) := cos (θ a - θ b)

omit [Fintype ι] in
theorem circle_unit (θ : ι → ℝ) : UnitData (circle θ) := by
  refine ⟨fun a b => ?_,fun a => ?_,fun a b => abs_cos_le_one _⟩
  · rw [circle,circle,←cos_neg,neg_sub]
  rw [circle,sub_self,cos_zero]

theorem circle_psd (θ : ι → ℝ) : PSD (circle θ) := by
  intro c
  have he : bil (circle θ) c c = (∑ i, c i*cos (θ i))^2 + (∑ i, c i*sin (θ i))^2 := by
    simp only [bil,circle,cos_sub,sq,mul_sum,mul_add,sum_add_distrib,
      mul_assoc,mul_comm,mul_left_comm]
  rw [he]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

def index (m i : ℕ) : Fin (m+1) := ⟨min i m,Nat.lt_succ_of_le (min_le_right _ _)⟩
def angle (m : ℕ) (a : Fin (m+1)) := (a.val:ℝ) * (π/2/m)
def mesh (N m : ℕ) := run N (circle (angle m)) N
def bound (N : ℕ) := exp (5*√N) * (π/2)

variable {m : ℕ}

theorem mesh_region (hN : 0 < N) (m : ℕ) :
    Region (mesh N m) (fun _ => M-4/N) :=
  run_region (circle_unit _) (circle_psd _) hN

theorem mesh_end (N : ℕ) (hm : 0 < m) : mesh N m (index m 0) (index m m) = 0 := by
  have he : circle (angle m) (index m 0) (index m m) = 0 := by
    simp only [circle,angle,index,min_eq_left (Nat.zero_le m),min_self,Nat.cast_zero,
      zero_mul,zero_sub,cos_neg]
    rw [show (m:ℝ) * (π/2/m) = π/2 by field_simp,cos_pi_div_two]
  rw [mesh,run,he,flow_zero]

theorem mesh_first (hi : i < m) :
    circle (angle m) (index m i) (index m (i+1)) = cos (π/2/m) := by
  simp only [circle,angle,index,min_eq_left hi.le,min_eq_left (show i+1 ≤ m from hi),
    Nat.cast_succ]
  rw [show (i:ℝ)*(π/2/m) - (i+1)*(π/2/m) = -(π/2/m) by ring,cos_neg]

theorem mesh_edge (hN : 0 < N) (hi : i < m) :
    2 - 2 * mesh N m (index m i) (index m (i+1)) ≤ (bound N/m)^2 := by
  have hm : 0 < m := by omega
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 ≤ cos (π/2/m) := by
    have he := div_le_self (show 0 ≤ π/2 by positivity) hm'
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,show 0 ≤ π/2/m by positivity],he⟩
  have hd := run_distance (circle_unit (angle m)) (circle_psd _) hN (index m i)
    (index m (i+1)) (by rwa [mesh_first hi])
  rw [mesh_first hi] at hd
  have h₁ := mul_le_mul_of_nonneg_left
    (one_sub_sq_div_two_le_cos (x := π/2/m)) (exp_pos (5*√N)).le
  have h₂ := mul_le_mul_of_nonneg_right
    (le_self_pow₀ (one_le_exp (x := 5*√N) (by positivity)) (by decide : 2 ≠ 0))
    (sq_nonneg (π/2/m))
  unfold mesh bound
  rw [mul_div_assoc,mul_pow]
  linarith only [hd,h₁,h₂]

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.mesh_region
#print axioms Lloyd.Joint.Arc.mesh_end
#print axioms Lloyd.Joint.Arc.mesh_edge
