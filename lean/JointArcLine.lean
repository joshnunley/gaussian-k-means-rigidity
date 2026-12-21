import JointArcMesh
import JointCurveWitness
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m i : ℕ} {s t h : ℝ} {v : ℕ → E}

def ramp (t : ℝ) (i : ℕ) := min 1 (max 0 (t-i))
def line (m : ℕ) (v : ℕ → E) (t : ℝ) :=
  v 0 + ∑ i ∈ range m, ramp t i • (v (i+1) - v i)

theorem line_cont (m : ℕ) (v : ℕ → E) : Continuous (line m v) := by
  unfold line ramp
  fun_prop

theorem ramp_sum (ht : 0 ≤ t) (ht' : t ≤ m) :
    ∑ i ∈ range m, ramp t i = t := by
  let f := fun i : ℕ => -max 0 (t-i)
  have he (i : ℕ) : ramp t i = f (i+1)-f i := by
    unfold f ramp
    rw [Nat.cast_succ]
    rcases le_total t (i:ℝ) with h|h
    · rw [max_eq_left (by linarith : t-i ≤ (0:ℝ)),min_eq_right zero_le_one,
        max_eq_left (by linarith : t-(i+1) ≤ (0:ℝ))];ring
    rw [max_eq_right (sub_nonneg.mpr h)]
    rcases le_total t (i+1:ℝ) with h'|h'
    · rw [max_eq_left (sub_nonpos.mpr h'),min_eq_right (by linarith)];ring
    rw [max_eq_right (sub_nonneg.mpr h'),min_eq_left (by linarith)];ring
  simp_rw [he]
  rw [sum_range_sub]
  unfold f
  rw [max_eq_left (sub_nonpos.mpr ht'),Nat.cast_zero,sub_zero,max_eq_right ht]
  ring

theorem line_at (v : ℕ → E) (hi : i ≤ m) : line m v i = v i := by
  have he : ∑ k ∈ range m, ramp i k • (v (k+1) - v k) =
      ∑ k ∈ range i, (v (k+1)-v k) := by
    rw [←sum_range_add_sum_Ico _ hi]
    have hz : ∑ k ∈ Ico i m, ramp i k • (v (k+1) - v k) = 0 := by
      apply sum_eq_zero
      intro k hk
      have h : (i:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
      rw [ramp,max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one,zero_smul]
    rw [hz,add_zero]
    refine sum_congr rfl fun k hk => ?_
    have h : (k:ℝ)+1 ≤ i := by exact_mod_cast mem_range.mp hk
    rw [ramp,min_eq_left (le_max_of_le_right (by linarith)),one_smul]
  rw [line,he,sum_range_sub,add_sub_cancel]

theorem line_lip (hv : ∀ i < m, dist (v i) (v (i+1)) ≤ h)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ m) :
    dist (line m v s) (line m v t) ≤ (t-s)*h := by
  rw [dist_comm,dist_eq_norm,line,line,add_sub_add_left_eq_sub,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he (i : ℕ) (hi : i ∈ range m) :
      ‖ramp t i • (v (i+1)-v i) - ramp s i • (v (i+1)-v i)‖ ≤
        (ramp t i - ramp s i)*h := by
    have hc : ramp s i ≤ ramp t i :=
      min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hst _))
    rw [←sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hc),
      ←dist_eq_norm,dist_comm]
    exact mul_le_mul_of_nonneg_left (hv i (mem_range.mp hi)) (sub_nonneg.mpr hc)
  refine (sum_le_sum he).trans ?_
  rw [←sum_mul,sum_sub_distrib,ramp_sum (hs.trans hst) ht,ramp_sum hs (hst.trans ht)]

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.line_lip
