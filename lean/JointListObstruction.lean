import JointAngleTransfer
open Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n d : ℕ → ℕ} {m : ℕ} {ε θ ρ L b : ℝ}

theorem RoundedAt.chain_cost [Fintype ι] {P : ι → ι → ℝ} (ht : RoundedAt P θ)
    (f : ℕ → ι) (hb : b ≤ 1) (h : ∀ k < m, b ≤ |P (f k) (f (k+1))|) :
    b ≤ |P (f 0) (f m)| + 2*θ := by
  obtain ⟨σ,U,hs,hu,_,he⟩ := ht
  have hf (i : ι) : |σ i| = 1 := by
    have hp : |σ i|^2 = 1 := by rw [sq_abs,sq,hs]
    nlinarith only [hp,abs_nonneg (σ i)]
  have hg (i j : ι) : abs (|P i j| - U i j) ≤ θ := by
    have ha := (abs_abs_sub_abs_le_abs_sub (σ i*σ j*P i j) (U i j)).trans (he i j)
    rwa [abs_mul,abs_mul,hf,hf,one_mul,one_mul,abs_of_nonneg (hu.nn i j)] at ha
  have hz : b-θ ≤ U (f 0) (f m) := by
    induction m with
    | zero =>
      have hx := abs_nonneg (σ (f 0)*σ (f 0)*P (f 0) (f 0)-U (f 0) (f 0))
      rw [hu.unit.diag];linarith only [hb,hx.trans (he _ _)]
    | succ m ih =>
      refine le_trans (le_min (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) ?_)
        (hu.tri _ _ (f m))
      linarith only [h m (Nat.lt_succ_self _),(abs_le.mp (hg (f m) (f (m+1)))).2]
  linarith only [hz,(abs_le.mp (hg (f 0) (f m))).1]

def FarList (m : ℕ) (score : E → ℝ) (ε ρ : ℝ) : Prop :=
  ∃ V : Fin (m+1) → E, (∀ i, ‖V i‖ = 1) ∧ (∀ i, M-score (V i) ≤ ε) ∧
    ∀ θ, RoundedAt (listGram V) θ → 1/2-ρ^2/4 ≤ θ

theorem ShortPath.far {score : E → ℝ} (h : ShortPath score 0 ε L)
    (hr : 0 < ρ) (hm : L < m*ρ) : FarList m score ε ρ := by
  obtain ⟨γ,hγ,hL,hg,hend⟩ := h
  obtain ⟨t,h0,h1,ht,he⟩ := sample_curve hγ hL hr hm
  let V : Fin (m+1) → E := fun i => γ (t i.val)
  let f : ℕ → Fin (m+1) := fun k => ⟨min k m,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hf (k : ℕ) (hk : k ≤ m) : V (f k) = γ (t k) := by
    simp only [V,f,min_eq_left hk]
  refine ⟨V,fun i => (hg _ (ht i.val)).1,fun i => (hg _ (ht i.val)).2,fun θ hθ => ?_⟩
  have hb (k : ℕ) (hk : k < m) : 1-ρ^2/2 ≤ |listGram V (f k) (f (k+1))| := by
    have hd := pow_le_pow_left₀ dist_nonneg (he k) 2
    rw [dist_eq_norm,norm_sub_sq_real,(hg _ (ht k)).1,(hg _ (ht (k+1))).1] at hd
    rw [listGram,hf k hk.le,hf (k+1) hk]
    exact le_trans (by linarith only [hd]) (le_abs_self _)
  have ha := hθ.chain_cost f (by linarith only [sq_nonneg ρ]) hb
  rw [listGram,hf 0 (Nat.zero_le m),hf m le_rfl,h0,h1] at ha
  linarith only [ha,hend]

theorem transfer_obstruction :
    ∃ C > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ n d : ℕ → ℕ, Lower n d → Regime n d → Typically n d (fun _ X =>
        ∀ ρ : ℝ, 0 < ρ → ∀ m : ℕ, exp (C/√ε) < m*ρ → FarList m (score X) ε ρ) := by
  obtain ⟨C,hC,h⟩ := construction_uniform
  refine ⟨C,hC,fun ε he he' n d hl a => ?_⟩
  exact (h ε he he' n d hl a).mono fun _ _ hp _ hr _ hm => hp.far hr hm

end Lloyd.Joint
#print axioms Lloyd.Joint.transfer_obstruction
