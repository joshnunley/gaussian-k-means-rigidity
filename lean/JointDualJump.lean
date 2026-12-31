import JointInitialJump
open Real Finset Matrix Filter Topology
open scoped MatrixOrder
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B P R X Y Z : Matrix ι ι ℝ} {w : ι → ℝ}
  {a t : ℝ} {α : Type} {L : Filter α} {p u : α → Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem dual_limit (hw : ∀ i, 0 < w i) (hp : Tendsto p L (𝓝 P)) (hi : Inside P)
    (hu : Tendsto u L (𝓝 X)) : Tendsto (fun s => dual w (p s) (u s)) L (𝓝 (dual w P X)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((entry_limit.mp hu i j).pow 2).div (entry_limit.mp (H_limit hp hi w) i j)
      (hi.positive hw i j).ne'

omit [DecidableEq ι] in
theorem dual_scale (w : ι → ℝ) (P Z : Matrix ι ι ℝ) (c : ℝ) :
    dual w P (c • Z) = c^2*dual w P Z := by
  simp only [dual,mul_sum,Matrix.smul_apply,smul_eq_mul,mul_pow,mul_div_assoc]

omit [DecidableEq ι] in
theorem quadratic_scale (A Z : Matrix ι ι ℝ) (c : ℝ) :
    quadratic A (c • Z) = c^2*quadratic A Z := by
  simp only [quadratic,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  ring

/-- The jump inequality with the two end tests in dual form. -/
theorem jump_dual (hw : ∀ i, 0 < w i) (hp : Inside P) (hq : Inside (P+X))
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hx : X ≠ 0) (hs : X.IsHermitian)
    (hr : R = P+t • X) (hsr : R.IsHermitian) (hz : Z = tangent w R X)
    (hn : Z.PosSemidef) (ha : A.PosDef) (hb : B.PosDef) (hy : Y = (1-t) • A + t • B) (hY : Y.PosDef)
    (h₁ : quadratic A Z ≤ dual w P Z) (h₂ : quadratic B Z ≤ dual w (P+X) Z) :
    pairing X Z < quadratic Y⁻¹ X := by
  have hm := hr.trans (line_mix P X t)
  have hR : Inside R := hm.symm ▸ hp.mix hq (Set.Ioo_subset_Icc_self ht)
  have hZ : Z.IsHermitian := hz.symm ▸ tangent_sym w hsr hs
  apply interior hY hZ hs
  have h₃ := dual_mix hw hp hq ht hx rfl hm hz
  rw [hz,dual_tangent hR hw,←hz] at h₃
  apply lt_of_le_of_lt _ h₃
  rw [hy,quadratic_swap _ Z]
  refine le_trans (quadratic_mix hn ha.isHermitian hb.isHermitian
    (Set.Ioo_subset_Icc_self ht)) ?_
  rw [quadratic_swap Z A,quadratic_swap Z B]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2.le))
    (mul_le_mul_of_nonneg_left h₂ ht.1.le)

/-- A stationary jump with the dual tests on small parts of the gradient
increment vanishes. -/
theorem rolle_dual (hw : ∀ i, 0 < w i) (hp : Inside P) (hq : Inside (P+X))
    (hP : P.PosSemidef) (hx : X.PosSemidef) (hb : B.PosDef) (hc : (B-a • X).PosDef)
    (he : G w (P+X) - G w P = B⁻¹*X*(B-a • X)⁻¹)
    (ht : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ h in 𝓝[>] (0:ℝ),
      quadratic B (diffG w P X t h) ≤ dual w P (diffG w P X t h) ∧
      quadratic (B-a • X) (diffG w P X t h) ≤ dual w (P+X) (diffG w P X t h)) :
    X = 0 := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (gap w P B X a) (gapSlope w P B X a t) t := by
    apply gap_deriv hb (segment_pos hb hc ht) hx.isHermitian
    rw [line_mix]; exact hp.mix hq ht
  have hl : gap w P B X a 0 = gap w P B X a 1 := by
    simp only [gap,residualLine,segment,zero_smul,add_zero,one_smul,←sub_eq_add_neg,
      ←he,sub_sub_cancel_left,zero_sub]
  obtain ⟨t,hm,hu⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) hl
    (fun s hs => hd s (Set.Ioo_subset_Icc_self hs))
  by_contra hn
  have hh := Set.Ioo_subset_Icc_self hm
  have hy : segment B X a t = (1-t) • B + t • (B-a • X) := by
    rw [segment,line_mix,←sub_eq_add_neg]
  have hg := diffG_limit hp hq hm w
  have h₁ : quadratic B (tangent w (P+t • X) X) ≤ dual w P (tangent w (P+t • X) X) := by
    refine le_of_tendsto_of_tendsto (quad_limit tendsto_const_nhds hg)
      (dual_limit hw tendsto_const_nhds hp hg) ((ht t hm).mono fun h hh => ?_)
    simp only [dual_scale,quadratic_scale]
    exact mul_le_mul_of_nonneg_left hh.1 (sq_nonneg _)
  have h₂ : quadratic (B-a • X) (tangent w (P+t • X) X) ≤
      dual w (P+X) (tangent w (P+t • X) X) := by
    refine le_of_tendsto_of_tendsto (quad_limit tendsto_const_nhds hg)
      (dual_limit hw tendsto_const_nhds hq hg) ((ht t hm).mono fun h hh => ?_)
    simp only [dual_scale,quadratic_scale]
    exact mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)
  have hv := jump_dual hw hp hq hm hn hx.isHermitian rfl
    (hP.add (hx.smul hh.1)).isHermitian rfl (tangent_pos hp hq hP hx hm w) hb hc hy
    (segment_pos hb hc hh) h₁ h₂
  exact (sub_pos.mpr hv).ne' hu

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.rolle_dual
