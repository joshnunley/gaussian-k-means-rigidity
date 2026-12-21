import JointNet
open MeasureTheory Real Finset Filter Topology
noncomputable section
namespace Lloyd.Joint
namespace Cover
variable {E Ω : Type} [MetricSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set E}
    {X : Ω → E → ℝ} {d i : ℕ} {r L : ℝ}

def Tails (X : Ω → E → ℝ) (A : Set E) (μ : Measure Ω) (d : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ r B : ℝ, dist x y ≤ r → 0 < r → 0 ≤ B →
    μ.real {ω | r*B ≤ |X ω x-X ω y|} ≤ 2*exp (-B^2*d/2)

def Good (F : E → ℝ) (S T : Finset E) (r B : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, dist x y ≤ r → |F x-F y| ≤ r*B

theorem pair_bound (h : Tails X A μ d) {S T : Finset E}
    (hs : ∀ x ∈ S, x ∈ A) (ht : ∀ x ∈ T, x ∈ A) (hr : 0 < r) (hl : 0 ≤ L) :
    μ.real {ω | ¬ Good (X ω) S T r L} ≤
      (S.card:ℝ) * (T.card * (2*exp (-L^2*d/2))) := by
  let bad := fun x y => {ω | dist x y ≤ r ∧ r*L < |X ω x-X ω y|}
  have he (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ T) :
      μ.real (bad x y) ≤ 2*exp (-L^2*d/2) := by
    by_cases hxy : dist x y ≤ r
    · exact (measureReal_mono (fun _ hw => hw.2.le)).trans (h x (hs x hx) y (ht y hy) r L hxy hr hl)
    simp only [bad,hxy,false_and,Set.ofPred_false,measureReal_empty]
    positivity
  have hin : {ω | ¬ Good (X ω) S T r L} ⊆ ⋃ x ∈ S, ⋃ y ∈ T, bad x y := by
    intro ω hw
    simp only [Set.mem_ofPred_eq,Good] at hw
    push Not at hw
    obtain ⟨x,hx,y,hy,hxy,hb⟩ := hw
    exact Set.mem_iUnion₂.mpr ⟨x,hx,Set.mem_iUnion₂.mpr ⟨y,hy,hxy,hb⟩⟩
  refine (measureReal_mono hin (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x hx
  rw [←nsmul_eq_mul,←sum_const]
  exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum (he x hx))

theorem sample_tails {n : ℕ} (hn : 0 < n) (hd : 0 < d) :
    Tails score {x : Space d | ‖x‖ = 1} (dataLaw n d) d :=
  fun _ hx _ hy _ _ hr hr' ha => score_both hn hd (Eq.trans hx (Eq.symm hy)) hr hr' ha

end Cover
end Lloyd.Joint
#print axioms Lloyd.Joint.Cover.pair_bound
