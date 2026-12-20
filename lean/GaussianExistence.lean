import CompactObjective
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [Nonempty ι] {A : ι → E} {i j : ι}


theorem bounded_ge (A : ι → E) (n : ℕ) :
    gain A ≤ boundedGain n (fun i => OnePoint.some (A i)) := by
  refine div_le_div_of_nonneg_right (integral_mono (top_int ..) (bd_int ..) ?_) (normalizer_pos E).le
  intro x
  dsimp only
  rw [bd_value]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) (kernel_pos x).le

theorem bounded_limit (A : ι → E) :
    Tendsto (fun n => boundedGain n (fun i => OnePoint.some (A i))) atTop (𝓝 (gain A)) := by
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (fun x => ‖kernel x*topScore A 0 x‖)
    (fun n => (bd_int ..).aestronglyMeasurable) (top_int A 0).norm
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [bd_value,norm_mul,norm_mul,Real.norm_eq_abs (max _ _),Real.norm_eq_abs (topScore ..)]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (norm_nonneg _)
    · exact (neg_abs_le _).trans (le_max_right ..)
    exact max_le (le_trans (by simp : -(n:ℝ) ≤ 0) (abs_nonneg _)) (le_abs_self _)
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-topScore A 0 x))]
    with n hn
  rw [bd_value,max_eq_right (neg_le.mp hn)]

/-- The compactified tuple needs to be competitive at every truncation
level. Sites at infinity can then all be replaced by zero. -/
theorem max_exists (ι E : Type*) [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ A : ι → E, ∀ B : ι → E, gain B ≤ gain A := by
  let S (n : ℕ) : Set (ι → OnePoint E) := {X | ∀ A : ι → E, gain A ≤ boundedGain n X}
  have hc (n : ℕ) : IsClosed (S n) := by
    unfold S
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (bounded_cont n)
  have hm (n : ℕ) : (S n).Nonempty := by
    obtain ⟨X,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (bounded_cont n (E:=E) (ι:=ι)).continuousOn
    exact ⟨X,fun A => (bounded_ge A n).trans (hx (mem_univ _))⟩
  have hd (n : ℕ) : S (n+1) ⊆ S n :=
    fun X hX A => (hX A).trans (bounded_mono (fun i x => clipped_down n (X i) x))
  obtain ⟨X,hX⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hm (hc 0).isCompact hc
  refine ⟨fun i => fill (X i),fun B => ?_⟩
  exact ge_of_tendsto (bounded_limit (fun i => fill (X i))) (Eventually.of_forall fun n =>
    (mem_iInter.mp hX n B).trans (bounded_mono fun i x => clipped_fill n (X i) x))

end Lloyd.Geometry
#print axioms Lloyd.Geometry.max_exists
