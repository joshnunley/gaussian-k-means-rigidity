import JointCurveCount
open Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {r A h b ε : ℝ}

def listGram {ι : Type} (V : ι → E) (i j : ι) := ⟪V i,V j⟫

def CounterList (m : ℕ) (score : E → ℝ) (η : ℝ) : Prop :=
  ∃ V : Fin (m+1) → E, (∀ i, ‖V i‖ = 1) ∧
    ¬ NearRegion (listGram V) (score ∘ V) η

def ShortPath (score : E → ℝ) (b ε L : ℝ) : Prop :=
  ∃ γ : ℝ → E, ContinuousOn γ (Set.Icc 0 1) ∧ LengthLe γ L ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, ‖γ t‖ = 1 ∧ M-score (γ t) ≤ ε) ∧
    |⟪γ 0,γ 1⟫| ≤ b

theorem short_to_list (hr : 0 < r) (hr' : r ≤ 1/4) (sc : ChainScale (1-r) A)
    (hh : 0 < h) (hu : h ≤ curveBound r A)
    (m : ℕ) (hm : exp (curveC r A/h) < m*(h/2))
    (hm' : (m:ℝ) < exp ((r * log 2 / (16*A))/h)) (score : E → ℝ)
    (p : ShortPath score (1-32*r) (price r*h^2) (exp (curveC r A/h))) :
    CounterList m score (allowance r h) := by
  obtain ⟨γ,hγ,hL,hgain,hend⟩ := p
  obtain ⟨t,h0,h1,ht,he⟩ := sample_curve hγ hL (by positivity : 0 < h/2) hm
  let V : Fin (m+1) → E := fun i => γ (t i.val)
  let f : ℕ → Fin (m+1) := fun k => ⟨min k m,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hf (k : ℕ) (hk : k ≤ m) : V (f k) = γ (t k) := by
    simp only [V,f,min_eq_left hk]
  refine ⟨V,fun i => (hgain _ (ht i.val)).1,?_⟩
  intro ha
  apply hm'.not_ge
  apply ha.chain hr hr' sc hh (le_min_iff.mp hu).1
    (le_min_iff.mp (le_min_iff.mp hu).2).1 (fun i => (hgain _ (ht i.val)).2) f m
  · intro k hk
    have hd := pow_le_pow_left₀ dist_nonneg (he k) 2
    rw [dist_eq_norm,norm_sub_sq_real,(hgain _ (ht k)).1,(hgain _ (ht (k+1))).1] at hd
    rw [listGram,hf k hk.le,hf (k+1) hk]
    linarith only [hd]
  rw [listGram,hf 0 (Nat.zero_le m),hf m le_rfl,h0,h1]
  exact (le_abs_self _).trans hend

/-- Uniform deterministic witness for a short high-scoring curve.
The list size and tolerance depend only on the endpoint bound and
score deficit, never on dimension, score function, or curve. -/
theorem path_witness (hb : 0 < b) (hb' : b < 1) :
    ∃ c > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ m : ℕ, ∃ η > (0:ℝ), ∀ (d : ℕ) (score : Space d → ℝ),
        ShortPath score b ε (exp (c/√ε)) → CounterList m score η := by
  let r := (1-b)/32
  have hr : 0 < r := by unfold r;linarith
  have hr' : r ≤ 1/4 := by unfold r;linarith
  obtain ⟨A,sc⟩ := scale_exists (show 1/2 ≤ 1-r by linarith) (by linarith)
  have ha : 0 < A := by linarith only [sc.large]
  have hp := price_pos hr
  have hc := curveC_pos hr ha
  have hB := curveBound_pos hr ha
  refine ⟨curveC r A*√(price r),by positivity,price r*(curveBound r A)^2,by positivity,?_⟩
  intro ε he he'
  let h := √(ε/price r)
  have hh : 0 < h := by unfold h;positivity
  have hu : h ≤ curveBound r A := sqrt_le_iff.mpr
    ⟨hB.le,(div_le_iff₀ hp).mpr (by rwa [mul_comm])⟩
  obtain ⟨m,hm,hm'⟩ := finite_test hr ha hh hu
  refine ⟨m,allowance r h,allowance_pos hr hh,?_⟩
  intro d score p
  apply short_to_list hr hr' sc hh hu m hm hm' score
  have h1 : price r*h^2 = ε := by
    unfold h
    rw [sq_sqrt (by positivity)]
    field_simp
  have h2 : curveC r A / h = curveC r A * √(price r) / √ε := by
    unfold h
    rw [sqrt_div he.le]
    field_simp
  rwa [h1,h2,show 1-32*r = b by unfold r; ring]

end Lloyd.Joint
#print axioms Lloyd.Joint.path_witness
