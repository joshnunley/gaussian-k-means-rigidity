import JointRowEvents
import JointSeedTransfer
import JointSecondOrder
/-! The algorithm of a plan reaches the correlations of the plan as scores, simultaneously for
finitely many unit combinations of the returned frame. -/
open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal
noncomputable section
namespace Lloyd.Joint
open Access Access.Exposure
open Access (Plan Datum datum data seeds)

/-- Score of a direction, for a matrix of rows. -/
def mscore {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  (√((n:ℝ)*d))⁻¹*∑ a, (|(X *ᵥ v) a|-center)

theorem mscore_meas {n d : ℕ} {α : Type*} [MeasurableSpace α] {X : α → Matrix (Fin n) (Fin d) ℝ}
    {v : α → Fin d → ℝ} (hX : Measurable X) (hv : Measurable v) :
    Measurable (fun x => mscore (X x) (v x)) := by
  have h := measurable_mvec hX hv
  have h' (a : Fin n) : Measurable (fun x => (X x *ᵥ v x) a) := (measurable_pi_apply a).comp h
  unfold mscore
  exact (Finset.measurable_sum _ fun a _ => (h' a).abs.sub_const _).const_mul _

variable {r m w : ℕ} (p : Plan r m w)

/-- One transcript: the score of the returned fit is controlled by the row averages. -/
theorem fill_score {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hr : r ≤ d) (ω : Fin n → unitInterval)
    (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (Y : Matrix (Fin n) (Fin d) ℝ) (q : Fin r → ℝ)
    (hq : q ⬝ᵥ q = 1) {τ e : ℝ} (hτ : 0 ≤ τ) (he : 0 ≤ e)
    (hF : (p.combine (rgt (p.machine ω) ξ))ᵀ * p.combine (rgt (p.machine ω) ξ) = 1)
    (h1 : ∀ k < (m+1)*w, p.Active k → rgt (p.machine ω) ξ k ⬝ᵥ rgt (p.machine ω) ξ k = 1)
    (h2 : ∀ k < (m+1)*w, ip (√(n:ℝ) • lft (p.machine ω) ξ k - fun a => p.φ k (data ω ξ a))
      (√(n:ℝ) • lft (p.machine ω) ξ k - fun a => p.φ k (data ω ξ a)) ≤ e^2)
    (h3 : Good (p.machine ω) ((m+1)*w) τ ξ)
    (h4 : stair (lft (p.machine ω) ξ) (fun k => (ξ k).2) ((m+1)*w) (fun k => p.c k ⬝ᵥ q) ⬝ᵥ
      stair (lft (p.machine ω) ξ) (fun k => (ξ k).2) ((m+1)*w) (fun k => p.c k ⬝ᵥ q) ≤ e^2*d) :
    let x : Fin n → Datum ((m+1)*w) := data ω ξ
    let M := fill (sim (p.machine ω) ξ ((m+1)*w)) Y
    (√((n:ℝ)*d))⁻¹*∑ a, (|∑ k : Fin ((m+1)*w), (p.c k ⬝ᵥ q)*(x a).2 k|-center) +
      (n:ℝ)⁻¹*∑ a, planSignal p q (x a) - (((m+1)*w:ℕ)*(τ+e)+e) ≤
      mscore M ((p.procedure n hr).output m ω M *ᵥ q) := by
  intro x M
  have h := second_order p ω ξ q hn hd hτ he h1 h2
    (fun k hk hl => by simpa using h3.len k hk hl) h4 (fun k hk => reading_abs p q hq hk)
  have hs (a : Fin n) : (M *ᵥ ((p.procedure n hr).output m ω M *ᵥ q)) a = seen p ω ξ q a := by
    have h₁ : (M*(p.procedure n hr).output m ω M) a =
        ∑ k ∈ Finset.range ((m+1)*w), img (p.machine ω) ξ k a • p.c k := by
      rw [p.output_known ω ξ hr Y]
      exact p.image_rows ω ξ Y hF a
    rw [mulVec_mulVec]
    change (M*(p.procedure n hr).output m ω M) a ⬝ᵥ q = _
    rw [h₁,sum_dotProduct,seen]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_dotProduct,smul_eq_mul,mul_comm]
  have hl (a : Fin n) : ∑ k : Fin ((m+1)*w), (p.c k ⬝ᵥ q)*(x a).2 k = lead p ξ q a := by
    rw [lead,Finset.sum_range]
    rfl
  have hp (a : Fin n) : planSignal p q (x a) =
      (∑ k ∈ Finset.range ((m+1)*w), (p.c k ⬝ᵥ q)*p.φ k (data ω ξ a))*phase (lead p ξ q a) := by
    rw [planSignal,hl,Finset.sum_range]
  simp_rw [mscore,hs,hl,hp,Finset.sum_sub_distrib,mul_sub]
  linarith

/-- The algorithm of a plan attains its correlations. -/
theorem plan_scores {ι : Type} [Fintype ι] (q : ι → Fin r → ℝ) (hq : ∀ i, q i ⬝ᵥ q i = 1)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ κ > 0, ∃ D₀ : ℕ, ∀ n d : ℕ,
    0 < n → D₀ ≤ d → √(d/n : ℝ) ≤ κ → ∀ hr : r ≤ d,
      ((seeds n).prod (gmat (Fin n) (Fin d))) {x | ∃ i,
        mscore x.2 ((p.procedure n hr).output m x.1 x.2 *ᵥ q i) ≤
          ∫ y, planSignal p (q i) y ∂(datum ((m+1)*w)) - ε} ≤ ENNReal.ofReal η := by
  classical
  set N := (m+1)*w with hN
  set e := ε/(8*(N+1)) with he
  have he₀ : 0 < e := by positivity
  have he₁ : (N:ℝ)*(e+e)+e ≤ ε/4 := by
    have h : e*(8*(N+1)) = ε := by rw [he];field_simp
    nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  obtain ⟨δ,h0,h1,hout⟩ := p.lefts_uniform 0 (show 0 < e^2 by positivity)
  set τ := min δ e with hτ
  have hτ₀ : 0 < τ := lt_min h0 he₀
  obtain ⟨κ₀,k0,D,hgood⟩ := good_event (C := 1) hτ₀ ((min_le_left _ _).trans_lt h1) le_rfl
  -- the three failure bounds
  let f₁ : ℕ → ℝ≥0∞ := fun d => ENNReal.ofReal (Real.exp (-(κ₀*d))) +
    ∑ _i : ι, ENNReal.ofReal (√2^N*Real.exp (-(e^2*d/4)))
  let B : (n : ℕ) → Set (Fin n → Datum N) := fun n => {x | ¬p.Typical 0 δ x} ∪ ⋃ i,
    {x | ε/4 ≤ |(n:ℝ)⁻¹*∑ a, planSignal p (q i) (x a) - ∫ y, planSignal p (q i) y ∂(datum N)|}
  let A : (n d : ℕ) → Set (Fin n → Datum N) := fun n d => ⋃ i,
    {x | (√((n:ℝ)*d))⁻¹*∑ a, (|∑ k : Fin N, (p.c k ⬝ᵥ q i)*(x a).2 k|-center) ≤ -(ε/4)}
  let f₃ : ℕ → ℝ≥0∞ := fun d => ∑ _i : ι, ENNReal.ofReal (2*Real.exp (-(ε/4)^2*d/4))
  have hexp {c : ℝ} (hc : 0 < c) : Tendsto (fun d : ℕ => Real.exp (-(c*d))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hreal {c C : ℝ} (hc : 0 < c) :
      Tendsto (fun d : ℕ => ENNReal.ofReal (C*Real.exp (-(c*d)))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((hexp hc).const_mul C)
    rwa [mul_zero,ENNReal.ofReal_zero] at h
  have t₁ : Tendsto f₁ atTop (𝓝 0) := by
    have h := hreal (C := 1) k0
    have h' := tendsto_finsetSum (Finset.univ : Finset ι) fun _ _ =>
      hreal (C := √2^N) (show 0 < e^2/4 by positivity)
    have h'' := h.add h'
    simp only [Finset.sum_const_zero,add_zero,one_mul] at h''
    refine h''.congr fun d => ?_
    simp only [f₁]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 4;ring
  have t₂ : Tendsto (fun n => (Measure.pi fun _ : Fin n => datum N) (B n)) atTop (𝓝 0) := by
    have h := (p.typical_prob 0 h0).add (tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
      planSignal_prob p (q i) (show 0 < ε/4 by positivity))
    simp only [Finset.sum_const_zero,add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun n => ?_
    refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measure_iUnion_le _).trans (le_of_eq ?_)
    rw [tsum_fintype]
  have t₃ : Tendsto f₃ atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset ι) fun _ _ =>
      hreal (C := 2) (show 0 < (ε/4)^2/4 by positivity)
    simp only [Finset.sum_const_zero] at h
    refine h.congr fun d => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 3;ring
  have hη₃ : (0:ℝ≥0∞) < ENNReal.ofReal (η/3) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.1 (t₂.eventually_le_const hη₃)
  have hbig (x : ℝ) : ∀ᶠ d : ℕ in atTop, x ≤ d := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.1 ((((((t₁.eventually_le_const hη₃).and
    (t₃.eventually_le_const hη₃)).and (eventually_ge_atTop D)).and (hbig (N/κ₀))).and
      (hbig δ⁻¹)).and (eventually_ge_atTop (max N₂ 1)))
  refine ⟨δ,h0,D₀,fun n d hn hd hu hr => ?_⟩
  obtain ⟨⟨⟨⟨⟨g₁,g₃⟩,hd₁⟩,hd₂⟩,hd₃⟩,hd₄⟩ := hD₀ d hd
  have hd₀ : 0 < d := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hd₄)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hdn : (d:ℝ) ≤ n := by
    have h := Real.sqrt_le_left zero_le_one |>.mp (hu.trans h1.le)
    rw [one_pow,div_le_one hn'] at h
    exact h
  have hNn : N₂ ≤ n := ((le_max_left _ _).trans hd₄).trans (by exact_mod_cast hdn)
  have hu' : |√(d/n:ℝ)-0| ≤ δ := by rwa [sub_zero,abs_of_nonneg (Real.sqrt_nonneg _)]
  set E : Set ((Fin n → unitInterval) × Matrix (Fin n) (Fin d) ℝ) := {x | ∃ i,
    mscore x.2 ((p.procedure n hr).output m x.1 x.2 *ᵥ q i) ≤
      ∫ y, planSignal p (q i) y ∂(datum N) - ε} with hE
  have hEm : MeasurableSet E := by
    have h : E = ⋃ i, {x | mscore x.2 ((p.procedure n hr).output m x.1 x.2 *ᵥ q i) ≤
        ∫ y, planSignal p (q i) y ∂(datum N) - ε} := by
      ext x;simp [hE]
    rw [h]
    refine MeasurableSet.iUnion fun i => measurableSet_le (mscore_meas measurable_snd ?_)
      measurable_const
    exact measurable_mvec ((p.procedure n hr).measurable_output m measurable_fst
      measurable_snd) measurable_const
  have hBm : MeasurableSet (B n ∪ A n d) := by
    refine ((p.measurableSet_typical 0 δ hn).union (MeasurableSet.iUnion fun i => ?_)).union
      (MeasurableSet.iUnion fun i => ?_)
    · have h : Measurable (fun x : Fin n → Datum N => ∑ a, planSignal p (q i) (x a)) :=
        Finset.measurable_sum _ fun a _ => (planSignal_meas p (q i)).comp (measurable_pi_apply a)
      exact measurableSet_le measurable_const ((h.const_mul _).sub_const _).abs
    · exact measurableSet_le (by fun_prop) measurable_const
  let F : (Fin n → unitInterval) → Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) := fun ω =>
    {ξ | ¬Good (p.machine ω) N τ ξ} ∪ ⋃ i, {ξ | e^2*d ≤
      stair (lft (p.machine ω) ξ) (fun k => (ξ k).2) N (fun k => p.c k ⬝ᵥ q i) ⬝ᵥ
        stair (lft (p.machine ω) ξ) (fun k => (ξ k).2) N (fun k => p.c k ⬝ᵥ q i)}
  have hF (ω : Fin n → unitInterval) : noise (Fin n) (Fin d) (F ω) ≤ f₁ d := by
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · refine hgood n d N hd₁ (by rwa [one_mul]) ?_ _
      rwa [div_le_iff₀ k0,mul_comm] at hd₂
    · refine (measure_iUnion_le _).trans ?_
      rw [tsum_fintype]
      exact Finset.sum_le_sum fun i _ => stair_tail (fun k ξ => lft (p.machine ω) ξ k)
        (fun k => measurable_lft _ k) (fun k ξ ζ h => lft_congr _ h) (fun ξ => frame_lft _ ξ) N _
        (reading_sq p (q i) (hq i)).le _
  have hmain := p.transfer (a := f₁ d) hEm hBm hF fun ω ξ Y hξ hx => by
    simp only [F,B,A,Set.mem_union,Set.mem_iUnion,not_or,not_exists] at hξ hx
    obtain ⟨hG,hs⟩ := hξ
    obtain ⟨⟨hT,ha⟩,hb⟩ := hx
    have hG := not_not.1 hG
    have hT := not_not.1 hT
    have hs (i : ι) : stair (lft (p.machine ω) ξ) (fun k => (ξ k).2) N (fun k => p.c k ⬝ᵥ q i) ⬝ᵥ
        stair (lft (p.machine ω) ξ) (fun k => (ξ k).2) N (fun k => p.c k ⬝ᵥ q i) < e^2*d :=
      not_le.1 (hs i)
    have ha (i : ι) : |(n:ℝ)⁻¹*∑ a, planSignal p (q i) (data ω ξ a) -
        ∫ y, planSignal p (q i) y ∂(datum N)| < ε/4 := not_le.1 (ha i)
    have hb (i : ι) : -(ε/4) < (√((n:ℝ)*d))⁻¹*∑ a, (|∑ k : Fin N, (p.c k ⬝ᵥ q i)*
        (data (K := N) ω ξ a).2 k|-center) := not_le.1 (hb i)
    obtain ⟨hf,hr₁,hl⟩ := hout n d hn hd₃ hu' ω ξ (hG.mono hτ₀ (min_le_left _ _)) hT
    simp only [hE,Set.mem_ofPred_eq,not_exists,not_le]
    intro i
    have h := fill_score p hn hd₀ hr ω ξ Y (q i) (hq i) he₀.le he₀.le hf hr₁ hl
      (hG.mono hτ₀ (min_le_right _ _)) (hs i).le
    have h' := (abs_lt.mp (ha i)).1
    have h'' := hb i
    simp only at h
    linarith
  refine hmain.trans ?_
  have hAp : (Measure.pi fun _ : Fin n => datum N) (A n d) ≤ f₃ d := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    refine Finset.sum_le_sum fun i _ => row_tail hn hd₀ ?_ (by positivity)
    have h := reading_sq p (q i) (hq i)
    rwa [Finset.sum_range] at h
  calc f₁ d + (Measure.pi fun _ : Fin n => datum N) (B n ∪ A n d) ≤
      ENNReal.ofReal (η/3) + (ENNReal.ofReal (η/3) + ENNReal.ofReal (η/3)) :=
        add_le_add g₁ ((measure_union_le _ _).trans (add_le_add (hN₂ n hNn) (hAp.trans g₃)))
    _ = ENNReal.ofReal η := by
        rw [←ENNReal.ofReal_add (by positivity) (by positivity),
          ←ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1;ring

end Lloyd.Joint
#print axioms Lloyd.Joint.plan_scores
