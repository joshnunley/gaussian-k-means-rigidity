import JointArcLine
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m i : ℕ} {s t h : ℝ} {v : ℕ → E}

def point (x : E) := ‖x‖⁻¹ • x
def path (m : ℕ) (v : ℕ → E) (t : ℝ) := point (line m v (m*t))

theorem point_unit {x : E} (hx : 1/2 ≤ ‖x‖) : ‖point x‖ = 1 := by
  rw [point,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (by linarith)

theorem point_fixed {x : E} (hx : ‖x‖ = 1) : point x = x := by
  rw [point,hx,inv_one,one_smul]

theorem restore {x : E} (hx : 1/2 ≤ ‖x‖) : ‖x‖ • point x = x := by
  rw [point,smul_smul,mul_inv_cancel₀ (by linarith),one_smul]

theorem point_lip {x y : E} (hx : 1/2 ≤ ‖x‖) (hy : 1/2 ≤ ‖y‖) :
    dist (point x) (point y) ≤ 4 * dist x y := by
  have he : ‖x‖ • (point x-point y) = (x-y) + (‖y‖-‖x‖) • point y := by
    rw [smul_sub,sub_smul,restore hx,restore hy];abel
  have h := norm_add_le (x-y) ((‖y‖-‖x‖) • point y)
  rw [←he,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs,point_unit hy,mul_one,abs_sub_comm] at h
  rw [dist_eq_norm,dist_eq_norm]
  linarith only [h,abs_norm_sub_norm_le x y,
    mul_le_mul_of_nonneg_right hx (norm_nonneg (point x-point y))]

structure Chords (m : ℕ) (v : ℕ → E) (h : ℝ) : Prop where
  nn : 0 ≤ h
  small : h ≤ 1/2
  unit : ∀ i ≤ m, ‖v i‖ = 1
  edge : ∀ i < m, dist (v i) (v (i+1)) ≤ h

namespace Chords
variable (a : Chords m v h)
include a

theorem near (ht : 0 ≤ t) (ht' : t ≤ m) :
    ∃ i ≤ m, dist (v i) (line m v t) ≤ h := by
  have hi := Nat.floor_le_of_le ht'
  have he := line_lip a.edge (Nat.cast_nonneg _) (Nat.floor_le ht) ht'
  rw [line_at v hi] at he
  exact ⟨_,hi,he.trans (mul_le_of_le_one_left a.nn (by linarith only [Nat.lt_floor_add_one t]))⟩

theorem norm_lower (ht : 0 ≤ t) (ht' : t ≤ m) : 1/2 ≤ ‖line m v t‖ := by
  obtain ⟨i,hi,he⟩ := a.near ht ht'
  rw [dist_eq_norm] at he
  have hb := (norm_sub_norm_le _ _).trans he
  rw [a.unit i hi] at hb
  linarith only [hb,a.small]

theorem rescale (ht : t ∈ Set.Icc (0:ℝ) 1) : 1/2 ≤ ‖line m v (m*t)‖ :=
  a.norm_lower (mul_nonneg (Nat.cast_nonneg _) ht.1)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) ht.2)

theorem continuous : ContinuousOn (path m v) (Set.Icc 0 1) := by
  have hc : ContinuousOn (fun t => line m v (m*t)) (Set.Icc 0 1) :=
    ((line_cont m v).comp ((continuous_const (y := (m:ℝ))).mul continuous_id')).continuousOn
  exact (hc.norm.inv₀ (fun t ht => ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le
    (a.rescale ht)))).smul hc

theorem at_zero : path m v 0 = v 0 := by
  rw [path,mul_zero,show (0:ℝ) = ((0:ℕ):ℝ) by norm_num,line_at v (Nat.zero_le m),
    point_fixed (a.unit _ (Nat.zero_le _))]

theorem at_one : path m v 1 = v m := by
  rw [path,mul_one,line_at v le_rfl,point_fixed (a.unit _ le_rfl)]

end Chords
end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.Chords.continuous
