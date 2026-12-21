import JointArcLength
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}

variable {ε δ : ℝ}

def constant := 25+2*π
theorem constant_pos : 0 < constant := by unfold constant; positivity
theorem bound_pos (N : ℕ) : 0 < bound N := by unfold bound; positivity

theorem choose_blocks (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ 4/(N:ℝ) ≤ ε/4 ∧ 4*bound N ≤ exp (constant/√ε) := by
  let N := ⌈16/ε⌉₊
  have hn : 16/ε ≤ N := Nat.le_ceil _
  have hu : (N:ℝ) < 16/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have hp : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hN : 0 < N := by exact_mod_cast hp
  refine ⟨N,hN,?_,?_⟩
  · rw [div_le_iff₀ hp]
    linarith only [(div_le_iff₀ he).mp hn]
  have hb : √N * √ε ≤ 5 := by
    rw [←sqrt_mul hp.le]
    have hs := (lt_div_iff₀ he).mp (show (N:ℝ)-1 < 16/ε by linarith)
    exact sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hv : √ε ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one, by simpa using he'⟩
  have hc : 5*√N+2*π ≤ constant/√ε := by
    rw [le_div_iff₀ (sqrt_pos_of_pos he),constant]
    linarith only [hb,mul_le_mul_of_nonneg_left hv pi_pos.le]
  refine le_trans ?_ (exp_le_exp.mpr hc)
  rw [exp_add,bound]
  have ha : 2*π ≤ exp (2*π) := by linarith only [add_one_le_exp (2*π)]
  linarith only [mul_le_mul_of_nonneg_left ha (exp_pos (5*√N)).le]

theorem choose_edges (N : ℕ) (hd : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ bound N/m ≤ 1/2 ∧ 4*(bound N/m) ≤ δ ∧
      4*(m:ℝ)*(bound N/m) ≤ 4*bound N := by
  let r := min (1/2) (δ/4)
  have hr : 0 < r := by unfold r; positivity
  have hb := bound_pos N
  obtain ⟨m,hm⟩ := exists_nat_gt (bound N/r)
  have hp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm.le
  have h : bound N/m ≤ r := (div_le_iff₀ hp).mpr (by
    rw [mul_comm];exact ((div_lt_iff₀ hr).mp hm).le)
  exact ⟨m,by exact_mod_cast hp,h.trans (min_le_left _ _),
    by linarith only [h.trans (show r ≤ δ/4 from min_le_right _ _)],
    by field_simp;exact le_rfl⟩

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.choose_blocks
#print axioms Lloyd.Joint.Arc.choose_edges
