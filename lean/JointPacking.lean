import JointSampleTail
open MeasureTheory Metric Real Finset
noncomputable section
namespace Lloyd.Joint
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {r : ℝ} {A : Set E} {S : Finset E}

theorem ball_volume (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) (hr : 0 < r) :
    μ.real (ball x r) = r ^ Module.finrank ℝ E * μ.real (ball 0 1) := by
  rw [Measure.real,Measure.addHaar_ball_of_pos μ x hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

def Sep (S : Finset E) (r : ℝ) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y

theorem packing (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) (hu : r ≤ 1)
    (hs : Sep S r) (hn : ∀ x ∈ S, ‖x‖ ≤ 1) :
    (S.card : ℝ) ≤ (3/r)^Module.finrank ℝ E := by
  have h₁ : 0 < r/2 := by positivity
  have hd : (S : Set E).PairwiseDisjoint (fun x => ball x (r/2)) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by linarith only [hs x hx y hy hxy])
  have hc : (⋃ x ∈ S, ball x (r/2)) ⊆ ball 0 (3/2) := by
    intro y hy
    obtain ⟨x,hx,he⟩ := Set.mem_iUnion₂.mp hy
    rw [mem_ball] at he ⊢
    refine (dist_triangle _ x _).trans_lt ?_
    rw [dist_zero_right]
    linarith only [he,hn x hx,hu]
  have ht : μ.real (⋃ x ∈ S, ball x (r/2)) ≤ μ.real (ball 0 (3/2)) :=
    measureReal_mono hc measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)
    (fun _ _ => measure_ball_lt_top.ne),ball_volume μ _ (by norm_num : (0:ℝ) < 3/2)] at ht
  simp_rw [ball_volume μ _ h₁] at ht
  rw [sum_const,nsmul_eq_mul,←mul_assoc] at ht
  have hv : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [show 3/r = (3/2)/(r/2) by field_simp,div_pow,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right ht hv

end Lloyd.Joint
#print axioms Lloyd.Joint.packing
