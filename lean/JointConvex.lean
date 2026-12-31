import JointLower
import JointPersistentShift
/-! At a fixed Gram matrix the targets of the region form a convex set. -/
open MeasureTheory ProbabilityTheory Real Filter Topology Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ} {y z : ι → ℝ} {n d : ℕ → ℕ}

/-- Every target of the region persists in samples. -/
theorem Region.persistent (h : Region P z) (a : Regime n d) : Trial.Persistent n d P z := by
  intro η hη hc
  obtain ⟨A,_,h₂,h₃⟩ := limited_products a h tendsto_id
  have h₄ := (h₃ η hη).add hc
  rw [add_zero] at h₄
  refine absurd (ge_of_tendsto h₄ (b := 1) ?_) (by norm_num)
  filter_upwards [a.dim.eventually_ge_atTop (Fintype.card ι)] with k hk
  have hu : (Set.univ : Set (Sample (n k) (d k))) ⊆
      {X | ¬∀ i, z i - score X ((A k).run X i) ≤ η} ∪ {X | Trial.achieves P z η X} := by
    intro X _
    by_cases hX : ∀ i, z i - score X ((A k).run X i) ≤ η
    · refine Or.inr ⟨(A k).run X,⟨fun i => ?_,fun i j => ?_⟩,hX⟩
      · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [←real_inner_self_eq_norm_sq,one_pow]
        exact (congrFun (congrFun (h₂ k hk X) i) i).trans (h.unit.diag i)
      · have := congrFun (congrFun (h₂ k hk X) i) j
        rw [listGram] at this
        change |⟪(A k).run X i,(A k).run X j⟫-P i j| ≤ η
        rw [this,sub_self,abs_zero]
        exact hη.le
    · exact Or.inl hX
  calc (1:ℝ) = (dataLaw (n k) (d k)).real Set.univ := by simp
    _ ≤ _ := (measureReal_mono hu).trans (measureReal_union_le _ _)

/-- A sequence of dimensions in the regime. -/
theorem regime_exists : Regime (fun k => (k+1)*(k+1)) (fun k => k+1) := by
  refine ⟨tendsto_add_atTop_nat 1,?_⟩
  refine (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
  have : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply,Nat.cast_mul]
  field_simp

/-- Every target of the region has blocks with arbitrarily small mass increments. -/
theorem Region.fine [Nonempty ι] (h : Region P z) : FineRegion P z := by
  classical
  exact Trial.fine_of_persistent regime_exists (h.persistent regime_exists)

/-- The last assertion of the joint sample theorem. -/
theorem region_convex (P : ι → ι → ℝ) : Convex ℝ {z | Region P z} := by
  classical
  intro z hz y hy s t hs ht hst
  rcases isEmpty_or_nonempty ι with hι|hι
  · have : s • z+t • y = z := funext fun i => isEmptyElim i
    rw [this];exact hz
  have h₁ := Region.persistent hz regime_exists
  have h₂ := Region.persistent hy regime_exists
  refine (Trial.region_of_below h₁.psd h₁.diag fun τ hτ => ?_).region
  obtain ⟨r,hr,hl⟩ := h₁.lift regime_exists hτ
  obtain ⟨r',hr',hl'⟩ := h₂.lift regime_exists hτ
  refine ⟨min r r',lt_min hr hr',fun θ h₀ h₁ hθ => ?_⟩
  have := (Trial.Quad.Below.of_persistent regime_exists
    (hl θ h₀ h₁ (hθ.trans (min_le_left _ _)))).mix (Trial.Quad.Below.of_persistent regime_exists
      (hl' θ h₀ h₁ (hθ.trans (min_le_right _ _)))) hs ht hst
  have he : (fun i => (s • z+t • y) i-τ) = fun i => s*(z i-τ)+t*(y i-τ) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination τ*hst
  rw [he]
  exact this

end Lloyd.Joint
#print axioms Lloyd.Joint.region_convex
