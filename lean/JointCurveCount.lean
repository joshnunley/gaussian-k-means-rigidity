import JointCurve

open Real
noncomputable section
namespace Lloyd.Joint
variable {h c r A : ℝ}

theorem choose_edges (hh : 0 < h) (hu : h ≤ 1/2) (hc : 0 < c) (hs : h ≤ c^2/16) :
    ∃ m : ℕ, exp (c/h) < m * (h/2) ∧ (m:ℝ) < exp (4*c/h) := by
  let x := c/h
  let L := exp x
  let m := ⌈L/(h/2)⌉₊ + 1
  have hp : 0 < x := by unfold x;positivity
  have hl : 1 ≤ L := one_le_exp hp.le
  have hl0 : 0 < L := exp_pos _
  have hl' : x ≤ L := by unfold L; linarith only [add_one_le_exp x]
  refine ⟨m,?_,?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < h/2)).mp
    unfold m
    rw [Nat.cast_succ]
    exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
  have hm : (m:ℝ) < L/(h/2)+2 := by
    unfold m
    rw [Nat.cast_succ]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ L/(h/2) by positivity)]
  have hb : 4/h ≤ x^2 := by
    unfold x
    rw [div_pow]
    apply (div_le_div_iff₀ hh (pow_pos hh 2)).mpr
    linarith only [mul_le_mul_of_nonneg_right hs hh.le,sq_nonneg h]
  have he : L/(h/2)+2 ≤ L*(4/h) := by
    rw [div_eq_mul_inv]
    field_simp
    linarith
  have ht : L*(4/h) ≤ L^4 := by
    calc
      _ ≤ L*L^2 := mul_le_mul_of_nonneg_left
        (hb.trans (pow_le_pow_left₀ hp.le hl' 2)) hl0.le
      _ ≤ L^4 := by
        rw [show L * L^2 = L^3 by ring]
        exact pow_le_pow_right₀ hl (by decide)
  have hex : exp (4*c/h) = L^4 := by
    unfold L x
    rw [show (4:ℝ)*c/h = (4:ℕ)*(c/h) by push_cast;ring,exp_nat_mul]
  exact hm.trans_le (he.trans (ht.trans hex.symm.le))

def curveC (r A : ℝ) := r * log 2 / (64*A)
def curveBound (r A : ℝ) := min (1/2) (min (r^2/256) ((curveC r A)^2/16))

theorem curveC_pos (hr : 0 < r) (ha : 0 < A) : 0 < curveC r A := by
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold curveC
  positivity

theorem curveBound_pos (hr : 0 < r) (ha : 0 < A) : 0 < curveBound r A := by
  have hl := curveC_pos hr ha
  unfold curveBound
  positivity

theorem finite_test (hr : 0 < r) (ha : 0 < A) (hh : 0 < h) (hu : h ≤ curveBound r A) :
    ∃ m : ℕ, exp (curveC r A/h) < m * (h/2) ∧
      (m:ℝ) < exp ((r * log 2 / (16*A))/h) := by
  have he := choose_edges hh (le_min_iff.mp hu).1 (curveC_pos hr ha)
    (le_min_iff.mp (le_min_iff.mp hu).2).2
  rwa [show 4*curveC r A = r * log 2 / (16*A) by unfold curveC; ring] at he

end Lloyd.Joint
#print axioms Lloyd.Joint.finite_test
