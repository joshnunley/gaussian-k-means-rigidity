import JointArcDistance
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ι → E} {S : ℕ → ι → E}

def outputs (N : ℕ) (v : ι → E) (S : ℕ → ι → E) : ℕ → ι → E
  | 0, a => √(step N 0) • v a
  | i+1, a => √(scale N i) • S i a

structure Design (N : ℕ) (P : ι → ι → ℝ) (v : ι → E) (S : ℕ → ι → E) : Prop where
  pos : 0 < N
  unit : UnitData P
  init : ∀ a b, ⟪v a,v b⟫ = P a b
  features : ∀ i a b, ⟪S i a,S i b⟫ = K (run N P (i+1) a b) - K (run N P i a b)

namespace Design
variable (d : Design N P v S)
include d
omit [Fintype ι]

theorem eq_gram (i : ℕ) (a b : ι) : gram (outputs N v S) i a b = run N P i a b := by
  induction i with
  | zero => rw [gram_zero]; rfl
  | succ k ih =>
    have he := gram_step (outputs N v S) k a b
    rw [ih] at he
    cases k with
    | zero =>
      rw [outputs,outputs,real_inner_smul_left,real_inner_smul_right,←mul_assoc,
        mul_self_sqrt (step_nn _ _),d.init,run,flow,sub_zero] at he
      exact he
    | succ k =>
      rw [outputs,outputs,real_inner_smul_left,real_inner_smul_right,←mul_assoc,
        mul_self_sqrt (scale_nonneg _ _),d.features] at he
      unfold run at he
      rw [run]
      linarith only [he,flow_step N k (P a b)]

theorem blocks : Blocks (outputs N v S) S N := by
  constructor
  · intro i hi a
    cases i with
    | zero => exact (d.pos.not_ge hi).elim
    | succ i => rw [outputs,scale_stop hi,sqrt_zero,zero_smul]
  · intro a
    rw [mass,d.eq_gram,run_diag d.unit d.pos,stop le_rfl]
  intro i _ a b
  rw [d.eq_gram,d.eq_gram,d.features]

theorem payment (hi : i < N) (a : ι) :
    ⟪outputs N v S (i+1) a,S i a⟫ = income N i := by
  rw [outputs,real_inner_smul_left,d.features,run_diag d.unit d.pos,run_diag d.unit d.pos]
  change √(scale N i)*feature N i = _
  rw [income,←scale_step hi,sqrt_mul (scale_nn hi),mul_assoc,mul_self_sqrt (feature_pos hi).le]

theorem score (a : ι) : M - gain (outputs N v S) S N a ≤ 4/N := by
  rw [gain,sum_congr (s₂ := range N) rfl (fun k hk => d.payment (mem_range.mp hk) a)]
  exact total_gain d.pos

end Design

theorem run_region (hp : UnitData P) (hs : PSD P) (hN : 0 < N) :
    Region (run N P N) (fun _ => M-4/N) := by
  obtain ⟨v,hv⟩ := factor hp.sym hs
  obtain ⟨S,hS⟩ := run_features hp hs hN
  have d : Design N P v S := ⟨hN,hp,hv,hS⟩
  intro e he
  refine ⟨_,N,outputs N v S,S,d.blocks,fun i j => ?_,fun i => ?_⟩
  · rw [d.eq_gram,sub_self,abs_zero];exact he.le
  linarith only [d.score i,he]

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.run_region
