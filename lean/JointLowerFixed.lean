import AccessSlim
import JointAlgorithm
import JointNearFactor
import JointPlanScores
import JointTypical
/-! For a target of the region and a fixed tolerance, an algorithm with a bounded number of
products returns a list with the exact Gram matrix and the target scores. -/
open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
open Access (seeds datum)
open Access.Exposure (gmat)
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ} {z : ι → ℝ}

theorem score_mscore {n d : ℕ} (X : Sample n d) (v : Space d) :
    score X v = mscore (Algorithm.rows X) v.ofLp := by
  have h (a : Fin n) : ⟪v,X a⟫ = (Algorithm.rows X *ᵥ v.ofLp) a := by
    rw [PiLp.inner_apply,mulVec,dotProduct]
    simp [Algorithm.rows]
  simp only [score,mscore,h]

/-- Image of a coefficient vector under an orthonormal frame. -/
theorem frame_inner {d r : ℕ} {W : Matrix (Fin d) (Fin r) ℝ} (hW : Wᵀ*W = 1) (x y : Fin r → ℝ) :
    ⟪(WithLp.toLp 2 (W *ᵥ x) : Space d),WithLp.toLp 2 (W *ᵥ y)⟫ = x ⬝ᵥ y := by
  have h : ⟪(WithLp.toLp 2 (W *ᵥ x) : Space d),WithLp.toLp 2 (W *ᵥ y)⟫ = (W *ᵥ x) ⬝ᵥ (W *ᵥ y) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  rw [h,dotProduct_mulVec,vecMul_mulVec,hW,vecMul_one]

theorem dot_inner {r : ℕ} (x y : Space r) : x.ofLp ⬝ᵥ y.ofLp = ⟪x,y⟫ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

/-- Removal of the random seed and correction of the reading vectors. -/
theorem seedless {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d w s m : ℕ} (Q : Access.Procedure Ω n d w s) {q c : ι → Space s} (t : ι → ℝ) {ρ τ η : ℝ}
    (hη : 0 ≤ η) (hq : ∀ i, ‖q i‖ = 1) (hc : ∀ i, ‖c i‖ = 1) (hcq : ∀ i, ‖q i-c i‖ ≤ ρ)
    (h : (μ.prod (gmat (Fin n) (Fin d))) {x | ∃ i,
      mscore x.2 (Q.output m x.1 x.2 *ᵥ (q i).ofLp) ≤ t i} ≤ ENNReal.ofReal η) :
    ∃ ω, (dataLaw n d).real {X | ∃ i,
      score X ((Algorithm.ofProcedure Q ω m fun i => (c i).ofLp).run X i) < t i-τ} ≤
        (dataLaw n d).real {X | ¬Arc.Modulus (score X) ρ τ} + η := by
  set E : Set (Ω × Matrix (Fin n) (Fin d) ℝ) := {x | ∃ i,
    mscore x.2 (Q.output m x.1 x.2 *ᵥ (q i).ofLp) ≤ t i} with hE
  have hEm : MeasurableSet E := by
    have h : E = ⋃ i, {x | mscore x.2 (Q.output m x.1 x.2 *ᵥ (q i).ofLp) ≤ t i} := by
      ext x;simp [hE]
    rw [h]
    refine MeasurableSet.iUnion fun i => measurableSet_le (mscore_meas measurable_snd ?_)
      measurable_const
    exact Access.Exposure.measurable_mvec (Q.measurable_output m measurable_fst
      measurable_snd) measurable_const
  rw [Measure.prod_apply hEm] at h
  obtain ⟨ω,hω⟩ := exists_le_lintegral (μ := μ)
    (measurable_measure_prodMk_left (ν := gmat (Fin n) (Fin d)) hEm).aemeasurable
  have hω' := hω.trans h
  refine ⟨ω,?_⟩
  have ho (M : Matrix (Fin n) (Fin d) ℝ) : (Q.output m ω M)ᵀ * Q.output m ω M = 1 := Q.orth _
  have hsub : {X | ∃ i, score X ((Algorithm.ofProcedure Q ω m fun i => (c i).ofLp).run X i) <
      t i-τ} ⊆ {X | ¬Arc.Modulus (score X) ρ τ} ∪ Algorithm.rows ⁻¹' (Prod.mk ω ⁻¹' E) := by
    rintro X ⟨i,hi⟩
    by_contra hcon
    rw [Set.mem_union,not_or] at hcon
    have h₁ : Arc.Modulus (score X) ρ τ := not_not.1 hcon.1
    have h₂ : ¬∃ i, mscore (Algorithm.rows X) (Q.output m ω (Algorithm.rows X) *ᵥ (q i).ofLp) ≤
      t i := hcon.2
    rw [Algorithm.run_ofProcedure] at hi
    have hn (x : Space s) (hx : ‖x‖ = 1) :
        ‖(WithLp.toLp 2 (Q.output m ω (Algorithm.rows X) *ᵥ x.ofLp) : Space d)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [←real_inner_self_eq_norm_sq,frame_inner (ho _),dot_inner,real_inner_self_eq_norm_sq,hx]
    have hdist : dist (WithLp.toLp 2 (Q.output m ω (Algorithm.rows X) *ᵥ (q i).ofLp) : Space d)
        (WithLp.toLp 2 (Q.output m ω (Algorithm.rows X) *ᵥ (c i).ofLp)) ≤ ρ := by
      rw [dist_eq_norm]
      refine le_trans (le_of_eq ?_) (hcq i)
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [←WithLp.toLp_sub,←mulVec_sub,←WithLp.ofLp_sub,←real_inner_self_eq_norm_sq,
        frame_inner (ho _),dot_inner,real_inner_self_eq_norm_sq]
    have h₃ := h₁ _ _ (hn _ (hq i)) (hn _ (hc i)) hdist
    have h₄ := not_le.1 (not_exists.1 h₂ i)
    rw [score_mscore X (WithLp.toLp 2 (Q.output m ω (Algorithm.rows X) *ᵥ (q i).ofLp))] at h₃
    linarith
  have hmap : (dataLaw n d).real (Algorithm.rows ⁻¹' (Prod.mk ω ⁻¹' E)) ≤ η := by
    rw [measureReal_def,←Measure.map_apply (rows_meas n d) (measurable_prodMk_left hEm),rows_law]
    exact ENNReal.toReal_le_of_le_ofReal hη hω'
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl hmap))

omit [Fintype ι] in
theorem ofProcedure_gram {Ω : Type} [MeasurableSpace Ω] {n d w s : ℕ}
    (Q : Access.Procedure Ω n d w s) (ω : Ω) (m : ℕ) (c : ι → Space s) (X : Sample n d) :
    listGram ((Algorithm.ofProcedure Q ω m fun i => (c i).ofLp).run X) = fun i j => ⟪c i,c j⟫ := by
  have ho : (Q.output m ω (Algorithm.rows X))ᵀ * Q.output m ω (Algorithm.rows X) = 1 := Q.orth _
  funext i j
  rw [listGram,Algorithm.run_ofProcedure,Algorithm.run_ofProcedure,frame_inner ho,dot_inner]

/-- Blocks near a target, with reading vectors of the exact Gram matrix. -/
theorem Region.reading [Nonempty ι] (h : Region P z) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r m, ∃ R S : ℕ → ι → Space r, Blocks R S (m+1) ∧ (∀ i, z i - gain R S (m+1) i ≤ ε) ∧
      ∃ c : ι → Space ((m+1)*r), (∀ i j, ⟪c i,c j⟫ = P i j) ∧
        ∀ i, ‖(WithLp.toLp 2 (Stack.stack (N := m+1) R i) : Space ((m+1)*r))-c i‖ ≤ ρ := by
  classical
  have hc₁ : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set e := min ε (ρ^2/Fintype.card ι) with he
  have he₀ : 0 < e := lt_min hε (by positivity)
  obtain ⟨r,N,R,S,hr,hb,hg,hz⟩ := h.wide (Fintype.card ι) he₀
  have hN : N ≠ 0 := by
    rintro rfl
    have := hb.unit (Classical.arbitrary ι)
    simp [mass_zero] at this
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  let q : ι → Space ((m+1)*r) := fun i => WithLp.toLp 2 (Stack.stack (N := m+1) R i)
  have hq (i j : ι) : ⟪q i,q j⟫ = gram R (m+1) i j := by
    rw [←dot_inner];exact Stack.stack_dot R i j
  obtain ⟨c,hc,hcq⟩ := near_factor (l := (m+1)*r) (hr.trans (Nat.le_mul_of_pos_left _ (by omega)))
    h.unit.sym h.psd q (e := e) (fun i j => by rw [hq];exact hg i j)
  refine ⟨r,m,R,S,hb,fun i => (hz i).trans (min_le_left _ _),c,hc,fun i => ?_⟩
  rw [norm_sub_rev]
  refine (abs_le_of_sq_le_sq' ?_ hρ.le).2
  refine (hcq i).trans ?_
  calc (Fintype.card ι:ℝ)*e ≤ Fintype.card ι*(ρ^2/Fintype.card ι) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁.le
    _ = ρ^2 := by field_simp

/-- A fixed tolerance. The number of products does not depend on the dimensions. -/
theorem fixed_algorithm (h : Region P z) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℕ, ∃ κ > 0, ∃ D : ℕ, ∀ n d : ℕ, 0 < n → D ≤ d → √(d/n : ℝ) ≤ κ →
      ∃ A : Algorithm n d ι, A.products ≤ C ∧ (∀ X, listGram (A.run X) = P) ∧
        (dataLaw n d).real {X | ∃ i, ε < z i - score X (A.run X i)} ≤ η := by
  rcases isEmpty_or_nonempty ι with hι|hι
  · refine ⟨0,1,one_pos,0,fun n d _ _ _ => ⟨Algorithm.fixed n d (fun i => isEmptyElim i),?_,?_,?_⟩⟩
    · simp [Algorithm.products,Algorithm.fixed]
    · exact fun X => funext fun i => isEmptyElim i
    · simp [hη.le]
  obtain ⟨ρ,hρ,hmod⟩ := score_modulus (show 0 < ε/4 by positivity)
  obtain ⟨r,m,R,S,hb,hz,c,hc,hcq⟩ := h.reading (show 0 < ε/4 by positivity) hρ
  obtain ⟨D,hD,hDg⟩ := Stack.displacement hb
  obtain ⟨w,p,_,⟨u⟩,hp⟩ := plan_signal Stack.cov_schedule hD (Stack.stack R)
    (show 0 < ε/8 by positivity)
  have hu (i : ι) : Stack.stack (N := m+1) R i ⬝ᵥ Stack.stack (N := m+1) R i = 1 := by
    rw [Stack.stack_dot];exact hb.unit i
  obtain ⟨κ,hκ,D₀,hs⟩ := plan_scores p (Stack.stack R) hu (show 0 < ε/8 by positivity)
    (show 0 < η/2 by positivity)
  have hbig : ∀ᶠ d : ℕ in atTop, 6*exp (-(d:ℝ)) ≤ η/2 := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 6
    rw [mul_zero] at h
    exact h.eventually_le_const (by positivity)
  obtain ⟨D₁,hD₁⟩ := eventually_atTop.1 hbig
  refine ⟨2*m*((m+1)*r),κ,hκ,max (max D₀ ((m+1)*r)) (max D₁ 1),fun n d hn hd hκ' => ?_⟩
  have hd₀ : D₀ ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hrd : (m+1)*r ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hd₁ : D₁ ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hd₂ : 0 < d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hp₁ := hs n d hn hd₀ hκ' hrd
  have hout (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) :
      (u.procedure n hrd).output m ω M = (p.procedure n hrd).output m ω M := u.output_eq ..
  simp_rw [←hout] at hp₁
  have hn₁ (x : Space ((m+1)*r)) (hx : ⟪x,x⟫ = 1) : ‖x‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [←real_inner_self_eq_norm_sq,hx,one_pow]
  obtain ⟨ω,hω⟩ := seedless (u.procedure n hrd)
    (q := fun i => WithLp.toLp 2 (Stack.stack (N := m+1) R i)) (c := c) (ρ := ρ) (τ := ε/4)
    (η := η/2) (fun i => ∫ y, planSignal p (Stack.stack R i) y ∂(datum ((m+1)*w)) - ε/8)
    (by positivity) (fun i => hn₁ _ (by rw [←dot_inner];exact hu i))
    (fun i => hn₁ _ (by rw [hc,h.unit.diag])) hcq hp₁
  refine ⟨Algorithm.ofProcedure (u.procedure n hrd) ω m fun i => (c i).ofLp,le_of_eq rfl,
    fun X => ?_,?_⟩
  · rw [ofProcedure_gram]
    funext i j
    exact hc i j
  refine (measureReal_mono ?_).trans (hω.trans ?_)
  · rintro X ⟨i,hi⟩
    refine ⟨i,?_⟩
    have h₆ := hp i
    rw [hDg i] at h₆
    have h₇ := hz i
    dsimp only
    linarith
  · calc _ ≤ η/2+η/2 := add_le_add ((hmod n d hn hd₂).trans (hD₁ d hd₁)) le_rfl
      _ = η := by ring

end Lloyd.Joint
#print axioms Lloyd.Joint.fixed_algorithm
