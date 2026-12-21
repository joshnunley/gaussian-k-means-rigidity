import JointArcFlow
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ}

theorem delta_le (hp : UnitData P) (hs : PSD P) (hN : 0 < N) (i : ℕ) (a b : ι) :
    run N P (i+1) a b - run N P i a b ≤ step N i := by
  have h := (run_pos hp hs hN i).2.entries
    (by intro j k;dsimp only;rw [run_sym hp.sym N (i+1) j k,run_sym hp.sym N i j k]) a b
  simp only [run_diag hp hN] at h
  change _ ≤ step N i * step N i at h
  nlinarith only [h,step_nn N i]

theorem run_evolves (hp : UnitData P) (hs : PSD P) (hN : 0 < N)
    (a b : ι) (h : 0 ≤ P a b) : Evolution N (entry (run N P) a b) := by
  refine ⟨rfl, fun i _ => flow_mono h N (Nat.zero_le i),fun i _ => ?_,
    fun i _ => flow_step N i _⟩
  unfold gap entry
  have he := delta_le hp hs hN i a b
  unfold step at he
  linarith only [he]

theorem run_distance (hp : UnitData P) (hs : PSD P) (hN : 0 < N)
    (a b : ι) (h : 0 ≤ P a b) :
    1-run N P N a b ≤ exp (5*√N)*(1-P a b) := by
  have he := (run_evolves hp hs hN a b h).terminal hN
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [gap,entry,run,flow,step,start hN,sub_zero]
  have hu := (le_abs_self _).trans (hp.bound a b)
  linarith only [mul_nonneg (sub_nonneg.mpr (level_le N 1)) (sub_nonneg.mpr hu)]

theorem run_features (hp : UnitData P) (hs : PSD P) (hN : 0 < N) :
    ∃ S : ℕ → ι → Space (Fintype.card ι), ∀ i a b, ⟪S i a,S i b⟫ =
      K (run N P (i+1) a b) - K (run N P i a b) := by
  refine Classical.axiomOfChoice (β := fun _ : ℕ => ι → Space (Fintype.card ι))
    (r := fun i s => ∀ a b, ⟪s a,s b⟫ = K (run N P (i+1) a b) - K (run N P i a b)) ?_
  intro k
  obtain ⟨h₁,h₂⟩ := run_pos hp hs hN k
  apply factor _ (kernel_order (run_sym hp.sym N k) (run_sym hp.sym N (k+1))
    h₁ h₂ (fun a => by rw [run_diag hp hN];exact level_le _ _))
  intro i j
  dsimp only
  rw [run_sym hp.sym N (k+1) i j,run_sym hp.sym N k i j]

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.run_distance
#print axioms Lloyd.Joint.Arc.run_features
