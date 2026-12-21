import JointFractionTail
import JointWindow
open scoped ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {d : ℕ} {V : ι → Space d}
    {A : κ → ι → Space d}
variable {n : ℕ} {u : κ → EuclideanSpace ℝ κ} {β : ℝ}
variable {P : ι → ι → ℝ} {z : ι → ℝ} {η r τ U : ℝ}

def momentTest (w : ι → ℝ) (P : ι → ι → ℝ) (d : ℕ) (H η p β U : ℝ) :=
  ∀ (κ : Type) [Fintype κ] [Nonempty κ],
    (Fintype.card κ : ℝ) ≤ exp (d*H) → ∀ A : κ → ι → Space d,
    (∀ s, A s ∈ window P η d) →
    ∃ u : κ → EuclideanSpace ℝ κ, (∀ s t, ⟪u s,u t⟫ = fieldGram w A s t) ∧
      gaussianMoment d u p β ≤ ENNReal.ofReal (exp (d*(p*β*U)))

/-- For each allowed resolution exponent and error, the comparison
parameters are fixed before dimension and the finite set of lists. -/
def TrialBound (P : ι → ι → ℝ) (w : ι → ℝ) (U : ℝ) :=
  ∀ H δ : ℝ, 0 ≤ H → 0 < δ → ∃ β p η : ℝ, 0 < β ∧ 0 < p ∧ p ≤ 1 ∧ 0 < η ∧
    ∀ d : ℕ, 0 < d → momentTest w P d H η p β (U+δ)

def entropy (ι : Type) [Fintype ι] (r : ℝ) := (Fintype.card ι:ℝ)*(3/r)

theorem entropy_bound (hr : 0 < r) {S : Finset (ι → Space d)}
    (hs : Net (window P η d) r (Fintype.card ι * d) S) :
    (Fintype.card (↥S):ℝ) ≤ exp (d*entropy ι r) := by
  rw [Fintype.card_coe,entropy,show (d:ℝ)*((Fintype.card ι:ℝ)*(3/r)) =
    ((Fintype.card ι*d:ℕ):ℝ)*(3/r) by push_cast;ring,exp_nat_mul]
  exact hs.size.trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [add_one_le_exp (3/r)]) _)

theorem net_upper (hn : 0 < n) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i)
    (hw' : 0 < ∑ i, w i) (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ β)
    (ht : β*ratioND n d ≤ 1) (hr : 0 < r)
    {S : Finset (ι → Space d)} (hs : Net (window P η d) r (Fintype.card ι * d) S)
    (h : momentTest w P d (entropy ι r) η p β U) (s : ℝ) :
    (dataLaw n d).real {X | ∃ V ∈ S, s ≤ weighted w V X} ≤
      exp (d*(replacementLoss w β*ratioND n d + p*β*U-p*β*s)) := by
  rcases S.eq_empty_or_nonempty with hS|hS
  · simp [hS];positivity
  let : Nonempty (↥S) := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  let A := fun i : ↥S => i.val
  have ha (i : ↥S) : A i ∈ window P η d := hs.inside _ i.property
  obtain ⟨u,hu,hg⟩ := h (↥S) (entropy_bound hr hs) A ha
  refine (measureReal_mono ?_).trans (sample_upper hn hd hw hw' (fun i => (ha i).1)
    hu hp hp' hb ht hg s)
  rintro X ⟨V,hV,hX⟩
  exact ⟨⟨V,hV⟩,hX⟩

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.net_upper
