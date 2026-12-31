import JointUpperInner
open Real Finset Matrix Filter Topology MeasureTheory
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial
variable {ι : Type} [Fintype ι] {n d : ℕ → ℕ} {P : ι → ι → ℝ} {z : ι → ℝ} {η θ τ r : ℝ} {k l : ℕ}

theorem fresh (V : ι → Space l) (h : 2*Fintype.card ι ≤ l) :
    ∃ e : ι → Space l, Orthonormal ℝ e ∧ ∀ i j, ⟪e i,V j⟫ = 0 := by
  classical
  let U := Submodule.span ℝ (Set.range V)
  let b := stdOrthonormalBasis ℝ Uᗮ
  have h₁ : Module.finrank ℝ U ≤ Fintype.card ι := finrank_range_le_card V
  have h₂ := U.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h₂
  have h₃ : Fintype.card ι ≤ Module.finrank ℝ Uᗮ := by omega
  let f : ι → Fin (Module.finrank ℝ Uᗮ) := fun i => Fin.castLE h₃ (Fintype.equivFin ι i)
  have hf : Function.Injective f := (Fin.castLE_injective h₃).comp (Fintype.equivFin ι).injective
  refine ⟨fun i => (b (f i) : Space l),?_,fun i j => ?_⟩
  · exact (b.orthonormal.comp f hf).comp_linearIsometry Uᗮ.subtypeₗᵢ
  · rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (K := U)
      (Submodule.subset_span (Set.mem_range_self j)) (b (f i)).2

/-- Mixing with the identity. -/
def lift [DecidableEq ι] (θ : ℝ) (P : ι → ι → ℝ) (i j : ι) : ℝ := (1-θ)*P i j+θ*(if i = j then 1 else 0)

variable [DecidableEq ι]

theorem achieves_lift {X : Sample k l} (h : achieves P z η X) (hd : 2*Fintype.card ι ≤ l)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hr : 2*√θ ≤ r) (hm : Arc.Modulus (score X) r τ) :
    achieves (lift θ P) (fun i => z i-τ) η X := by
  obtain ⟨V,hV,hz⟩ := h
  obtain ⟨e,he,ho⟩ := fresh V hd
  have ho' (i j : ι) : ⟪V i,e j⟫ = 0 := by rw [real_inner_comm]; exact ho j i
  have h₁ : √(1-θ)*√(1-θ) = 1-θ := mul_self_sqrt (by linarith)
  have h₂ : √θ*√θ = θ := mul_self_sqrt hθ
  let W : ι → Space l := fun i => √(1-θ) • V i+√θ • e i
  have hg (i j : ι) : ⟪W i,W j⟫ = lift θ (fun i j => ⟪V i,V j⟫) i j := by
    simp only [W,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,ho,ho',
      orthonormal_iff_ite.mp he,lift]
    linear_combination ⟪V i,V j⟫*h₁+(if i = j then (1:ℝ) else 0)*h₂
  have hu (i : ι) : ‖W i‖ = 1 := by
    have h₃ : ⟪W i,W i⟫ = 1 := by
      rw [hg,lift,real_inner_self_eq_norm_sq,hV.1 i,if_pos rfl]; ring
    rw [real_inner_self_eq_norm_sq] at h₃
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h₃,one_pow])
  refine ⟨W,⟨hu,fun i j => ?_⟩,fun i => ?_⟩
  · have h₃ : ⟪W i,W j⟫-lift θ P i j = (1-θ)*(⟪V i,V j⟫-P i j) := by rw [hg,lift,lift]; ring
    have h₄ : |⟪V i,V j⟫-P i j| ≤ η := hV.2 i j
    change |⟪W i,W j⟫-Trial.lift θ P i j| ≤ η
    rw [h₃,abs_mul,abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h₄
  · have h₃ : dist (V i) (W i) ≤ r := by
      refine le_trans ?_ hr
      rw [dist_eq_norm,show V i-W i = (1-√(1-θ)) • V i-√θ • e i by simp only [W]; module]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,norm_smul,hV.1 i,he.1 i,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sqrt_nonneg θ)]
      have h₄ : √(1-θ) ≤ 1 := sqrt_le_one.mpr (by linarith)
      rw [abs_of_nonneg (by linarith)]
      have h₅ : 1 ≤ √(1-θ)+√θ := by
        have := sqrt_nonneg (1-θ); have := sqrt_nonneg θ
        nlinarith [mul_nonneg (sqrt_nonneg (1-θ)) (sqrt_nonneg θ)]
      linarith
    have := hm (V i) (W i) (hV.1 i) (hu i) h₃
    linarith [hz i]

theorem Persistent.lift (h : Persistent n d P z) (a : Regime n d) (hτ : 0 < τ) :
    ∃ r > (0:ℝ), ∀ θ, 0 ≤ θ → θ ≤ 1 → 2*√θ ≤ r → Persistent n d (Trial.lift θ P) (fun i => z i-τ) := by
  obtain ⟨r,hr,hm⟩ := a.modulus hτ
  refine ⟨r,hr,fun θ hθ hθ' hrθ η hη hc => h η hη ?_⟩
  have h₁ := hc.add hm
  rw [add_zero] at h₁
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h₁
  filter_upwards [a.dim.eventually (eventually_ge_atTop (2*Fintype.card ι))] with k hk
  refine le_trans (measureReal_mono fun X hX => ?_) (measureReal_union_le _ _)
  by_cases hM : Arc.Modulus (score X) r τ
  · exact Or.inl (achieves_lift hX hk hθ hθ' hrθ hM)
  · exact Or.inr hM

omit [Fintype ι] [DecidableEq ι] in
theorem Persistent.near (h : Persistent n d P z) (hη : 0 < η) :
    ∃ l, ∃ V : ι → Space l, (∀ i, ‖V i‖ = 1) ∧ ∀ i j, |⟪V i,V j⟫-P i j| ≤ η := by
  by_contra hc
  refine h η hη (tendsto_const_nhds.congr fun k => ?_)
  have : {X : Sample (n k) (d k) | achieves P z η X} = ∅ := by
    ext X
    simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
    rintro ⟨V,hV,_⟩
    exact hc ⟨_,V,hV.1,hV.2⟩
  rw [this,measureReal_empty]

omit [Fintype ι] [DecidableEq ι] in
theorem Persistent.diag (h : Persistent n d P z) (i : ι) : P i i = 1 := by
  by_contra hc
  have h₁ := abs_pos.mpr (sub_ne_zero.mpr hc)
  obtain ⟨l,V,hV,hg⟩ := h.near (half_pos h₁)
  have h₂ := hg i i
  rw [real_inner_self_eq_norm_sq,hV,one_pow,abs_sub_comm] at h₂
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem Persistent.sym (h : Persistent n d P z) : Sym P := by
  intro i j
  by_contra hc
  have h₁ := abs_pos.mpr (sub_ne_zero.mpr hc)
  obtain ⟨l,V,hV,hg⟩ := h.near (show 0 < |P i j-P j i|/3 by positivity)
  have h₂ := hg i j
  have h₃ := hg j i
  rw [real_inner_comm] at h₃
  rw [abs_sub_comm] at h₂
  have := abs_sub_le (P i j) ⟪V i,V j⟫ (P j i)
  linarith

omit [DecidableEq ι] in
theorem Persistent.psd (h : Persistent n d P z) : (Matrix.of P).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; simpa using h.sym j i
  rw [star_trivial]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let s := ∑ i, |x i|
  obtain ⟨l,V,hV,hg⟩ := h.near (show 0 < ε/(s^2+1) by positivity)
  have h₁ : 0 ≤ ‖∑ i, x i • V i‖^2 := sq_nonneg _
  rw [←real_inner_self_eq_norm_sq] at h₁
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right] at h₁
  have h₂ : ∑ i, ∑ j, x i*(x j*⟪V j,V i⟫) ≤ x ⬝ᵥ Matrix.of P *ᵥ x+ε/(s^2+1)*s^2 := by
    have e₁ : x ⬝ᵥ Matrix.of P *ᵥ x = ∑ i, ∑ j, x i*(x j*P j i) := by
      rw [sum_comm]
      simp only [dotProduct,mulVec,mul_sum,Matrix.of_apply]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have e₂ : ε/(s^2+1)*s^2 = ∑ i, ∑ j, ε/(s^2+1)*(|x i| * |x j|) := by
      rw [sq,sum_mul_sum]; simp only [mul_sum]
    rw [e₁,e₂,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h₃ := mul_le_mul_of_nonneg_right (hg j i) (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
    have h₄ := le_abs_self ((⟪V j,V i⟫-P j i)*(x i*x j))
    rw [abs_mul,abs_mul] at h₄
    nlinarith
  have h₃ : ε/(s^2+1)*s^2 ≤ ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg s]
  linarith only [h₁,h₂,h₃]

/-- Closure at singular matrices. -/
theorem region_of_below [Nonempty ι] (hP : (Matrix.of P).PosSemidef) (hd : ∀ i, P i i = 1)
    (hl : ∀ τ > 0, ∃ r > (0:ℝ), ∀ θ, 0 ≤ θ → θ ≤ 1 → 2*√θ ≤ r →
      Quad.Below (Matrix.of (Trial.lift θ P)) (fun i => z i-τ)) : FineRegion P z := by
  intro η hη
  obtain ⟨r,hr,hl⟩ := hl (η/2) (half_pos hη)
  let θ := min (min 1 (η/4)) ((r/2)^2)
  have hθ : 0 < θ := by positivity
  have hθ₁ : θ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ₂ : θ ≤ η/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hθ₃ : √θ ≤ r/2 := sqrt_le_iff.mpr ⟨by positivity,min_le_right _ _⟩
  have hp := hl θ hθ.le hθ₁ (by linarith)
  have hpd : (Matrix.of (Trial.lift θ P)).PosDef := by
    have e : Matrix.of (Trial.lift θ P) = (1-θ) • Matrix.of P+θ • (1 : Matrix ι ι ℝ) := by
      ext i j; simp [Trial.lift,Matrix.one_apply]
    rw [e]
    exact PosDef.posSemidef_add (hP.smul (sub_nonneg.mpr hθ₁)) (PosDef.one.smul hθ)
  have hu (i : ι) : Matrix.of (Trial.lift θ P) i i = 1 := by
    rw [Matrix.of_apply,Trial.lift,hd,if_pos rfl]; ring
  obtain ⟨l,N,R,S,hb,hg,hz,hm⟩ := Quad.region_inner hpd hu hp (η/2) (half_pos hη)
  refine ⟨l,N,R,S,hb,fun i j => ?_,fun i => ?_,fun n i => (hm n i).trans (half_le_self hη.le)⟩
  · have h₁ := hg i j
    have h₂ : |Trial.lift θ P i j-P i j| ≤ η/2 := by
      have e : Trial.lift θ P i j-P i j = θ*((if i = j then 1 else 0)-P i j) := by rw [Trial.lift]; ring
      have h₃ : |P i j| ≤ 1 := Quad.corr_bound hP hd i j
      rw [e,abs_mul,abs_of_pos hθ]
      have h₄ : |(if i = j then (1:ℝ) else 0)-P i j| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        split_ifs <;> simp <;> linarith
      nlinarith
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves η))
  · linarith [hz i]

theorem fine_of_persistent [Nonempty ι] (a : Regime n d) (h : Persistent n d P z) : FineRegion P z :=
  region_of_below h.psd h.diag fun τ hτ => by
    obtain ⟨r,hr,hl⟩ := h.lift a hτ
    exact ⟨r,hr,fun θ h₀ h₁ h₂ => Quad.Below.of_persistent a (hl θ h₀ h₁ h₂)⟩

/-- Every persistent target is a block target. -/
theorem region_of_persistent [Nonempty ι] (a : Regime n d) (h : Persistent n d P z) : Region P z :=
  (fine_of_persistent a h).region

end Trial

/-- The upper half of the joint sample theorem. -/
theorem upper {n d : ℕ → ℕ} (a : Regime n d) : Upper n d :=
  Trial.upper_from_persistence a fun _ _ _ h => Trial.region_of_persistent a h

end Lloyd.Joint
#print axioms Lloyd.Joint.upper
