import JointGridBounds
open Real
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ}

theorem fine_grid {e m : ℝ} (he : 0 < e) (hm : 0 ≤ m) :
    ∃ N h, 0 < h ∧ tick h N = 1 ∧ h ≤ e ∧ √h * m ≤ e := by
  let b := min e ((e/(m+1))^2)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/b)
  have hn : (0:ℝ) < N := lt_trans (by positivity) hN
  have hh : 1/(N:ℝ) ≤ b := (div_le_iff₀ hn).mpr (by
    rw [mul_comm];exact ((div_lt_iff₀ hb).mp hN).le)
  refine ⟨N,1/(N:ℝ),by positivity,by unfold tick;field_simp,hh.trans (min_le_left _ _),?_⟩
  have hs : √(1/(N:ℝ)) ≤ e/(m+1) :=
    sqrt_le_iff.mpr ⟨by positivity,hh.trans (min_le_right _ _)⟩
  have hr := (le_div_iff₀ (show 0 < m+1 by positivity)).mp hs
  linarith only [hr,sqrt_nonneg (1/(N:ℝ))]

/-- Every signed hierarchy is realized at the ceiling in the closed
finite-block region. The realizing Grams approach P to arbitrary
accuracy. Imposing the exact Gram on a sample is a separate step. -/
theorem hierarchy_region (hp : UnitData P) (hh : Hierarchy P) :
    Region P (fun _ => M) := by
  intro e he
  obtain ⟨N,h,hpos,hl,hu,he'⟩ := fine_grid he (Nat.cast_nonneg (Fintype.card ι))
  obtain ⟨σ,hσ,ha,hm⟩ := hh
  have hg : TreeGrid P σ h N := ⟨hp,hσ,ha,hm,hpos,hl⟩
  exact ⟨_,N,roots P σ h N,features P σ h,hg.blocks,fun i j => (hg.terminal i j).trans hu,
    fun i => (hg.gain_lower i).trans he'⟩

theorem optimal_region :
    Region P (fun _ => M) ↔ UnitData P ∧ Hierarchy P :=
  ⟨fun a => ⟨a.unit,a.hierarchy⟩,fun h => hierarchy_region h.1 h.2⟩

end Lloyd.Joint
#print axioms Lloyd.Joint.optimal_region
