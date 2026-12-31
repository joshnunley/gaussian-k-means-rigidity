import JointDualExist
import JointDualJump
open Real Finset Matrix Filter Topology
open scoped MatrixOrder
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a β M e c η t h : ℝ} {w : ι → ℝ}
  {P Q R X Z D D' : Matrix ι ι ℝ}

/-- Two adjacent layers of a minimizer, with the second order tests at both
ends up to an additive error. All data stay in a fixed compact set. -/
structure Edge (a β M e c η : ℝ) (w : ι → ℝ) (Q X D D' : Matrix ι ι ℝ) (r : ℝ) : Prop where
  weight : w ∈ simplex ι a
  rate : r ∈ Set.Icc 0 β
  base : Q.PosSemidef
  step : X.PosSemidef
  box₀ : ∀ i j, |Q i j| ≤ c
  box₁ : ∀ i j, |(Q+X) i j| ≤ c
  left : D ∈ capsule ι M e
  right : D' ∈ capsule ι M e
  inverse : D'⁻¹ = D⁻¹-r • X
  stationary : G w (Q+X)-G w Q = D*X*D'
  test : ∀ Z, 0 ≤ Z → Z ≤ G w (Q+X)-G w Q →
    quadratic D⁻¹ Z ≤ dual w Q Z+η ∧ quadratic D'⁻¹ Z ≤ dual w (Q+X) Z+η

theorem compact_ultra {E : Type} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    (U : Ultrafilter ℕ) {f : ℕ → E} (h : ∀ n, f n ∈ K) : ∃ x ∈ K, Tendsto f U (𝓝 x) :=
  hK.ultrafilter_le_nhds (U.map f) (by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact Filter.univ_mem' h)

omit [DecidableEq ι] in
theorem diffG_range (hp : Inside Q) (hq : Inside (Q+X)) (hP : Q.PosSemidef)
    (hx : X.PosSemidef) (ht : 0 ≤ t) (hh : 0 ≤ h) (hl : t+h ≤ 1) (w : ι → ℝ) :
    0 ≤ diffG w Q X t h ∧ diffG w Q X t h ≤ G w (Q+X)-G w Q := by
  have hu : t+h ∈ Set.Icc (0 : ℝ) 1 := ⟨add_nonneg ht hh,hl⟩
  have hh' : Inside (Q+(t+h) • X) := by rw [line_mix];exact hp.mix hq hu
  have he := smul_le_smul_of_nonneg_right (le_add_of_nonneg_right hh (a := t))
    (Matrix.nonneg_iff_posSemidef.mpr hx)
  exact ⟨sub_nonneg.mpr (G_mono (hP.add (hx.smul ht)) (add_le_add le_rfl he) hh' w),
    sub_le_sub (G_between hp hq hP hx hu w).2
      (G_between hp hq hP hx ⟨ht,(le_add_of_nonneg_right hh).trans hl⟩ w).1⟩

/-- Uniformly small increments: a small error in the tests forces a small step. -/
theorem edge_small (ha : 0 < a) (hc : c < 1) (he : 0 < e) (β M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (w : ι → ℝ) (Q X D D' : Matrix ι ι ℝ) (r : ℝ),
      Edge a β M e c η w Q X D D' r → Matrix.trace X ≤ ε := by
  by_contra! hn
  choose w Q X D D' r hE hX using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨w₀,hw₀,tw⟩ := compact_ultra (simplex_compact ha.le) U fun n => (hE n).weight
  obtain ⟨Q₀,hQ₀,tQ⟩ := compact_ultra (box_compact c) U fun n => (hE n).box₀
  obtain ⟨R₀,hR₀,tR⟩ := compact_ultra (box_compact c) U fun n => (hE n).box₁
  obtain ⟨D₀,hD₀,tD⟩ := compact_ultra (capsule_compact M e) U fun n => (hE n).left
  obtain ⟨D₁,hD₁,tD'⟩ := compact_ultra (capsule_compact M e) U fun n => (hE n).right
  obtain ⟨r₀,hr₀,tr⟩ := compact_ultra (isCompact_Icc (a := (0:ℝ)) (b := β)) U fun n => (hE n).rate
  let X₀ := R₀-Q₀
  have tX : Tendsto X U (𝓝 X₀) := by
    have := tR.sub tQ
    simpa only [add_sub_cancel_left] using this
  have hXR : Q₀+X₀ = R₀ := add_sub_cancel _ _
  have hi₀ : Inside Q₀ := fun i j => (hQ₀ i j).trans_lt hc
  have hi₁ : Inside (Q₀+X₀) := fun i j => by rw [hXR]; exact (hR₀ i j).trans_lt hc
  have hw : ∀ i, 0 < w₀ i := fun i => ha.trans_le (hw₀.1 i)
  have pD := capsule_pos he hD₀
  have pD' := capsule_pos he hD₁
  have hQ := psd_limit tQ (Eventually.of_forall fun n => (hE n).base)
  have hX' := psd_limit tX (Eventually.of_forall fun n => (hE n).step)
  have iD := inv_limit tD pD.det_pos.ne'
  have iD' := inv_limit tD' pD'.det_pos.ne'
  have hv : D₁⁻¹ = D₀⁻¹-r₀ • X₀ := tendsto_nhds_unique iD' (by
    have := iD.sub (tr.smul tX)
    exact this.congr fun n => (hE n).inverse.symm)
  have gl {f : ℕ → Matrix ι ι ℝ} {F : Matrix ι ι ℝ} (hf : Tendsto f U (𝓝 F)) :
      Tendsto (fun n => G (w n) (f n)) U (𝓝 (G w₀ F)) := by
    have h := tendsto_pi_nhds.mp tw
    exact entry_limit.mpr fun i j => ((h i).mul (h j)).mul
      ((K_cont.tendsto _).comp (entry_limit.mp hf i j))
  have hs : G w₀ (Q₀+X₀)-G w₀ Q₀ = D₀⁻¹⁻¹*X₀*(D₀⁻¹-r₀ • X₀)⁻¹ := by
    rw [←hv,nonsing_inv_nonsing_inv _ (PosDef.unit pD),nonsing_inv_nonsing_inv _ (PosDef.unit pD')]
    exact tendsto_nhds_unique ((gl (tQ.add tX)).sub (gl tQ))
      (((tD.mul tX).mul tD').congr fun n => (hE n).stationary.symm)
  have hz : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have dl {f g : ℕ → Matrix ι ι ℝ} {F Z : Matrix ι ι ℝ} (hf : Tendsto f U (𝓝 F)) (hF : Inside F)
      (hg : Tendsto g U (𝓝 Z)) : Tendsto (fun n => dual (w n) (f n) (g n)) U (𝓝 (dual w₀ F Z)) := by
    have h := tendsto_pi_nhds.mp tw
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((entry_limit.mp hg i j).pow 2).div (((h i).mul (h j)).mul ?_) (hF.positive hw i j).ne'
    have hm := entry_limit.mp hf i j
    exact tendsto_const_nhds.div
      (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hm.pow 2)))
      (sqrt_pos_of_pos (inner_pos (hF i j))).ne'
  have hzero := rolle_dual hw hi₀ hi₁ hQ hX' pD.inv (hv ▸ pD'.inv) hs (fun t ht => by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
    have hl : t+h ≤ 1 := by linarith [hh.2]
    have hd : Tendsto (fun n => diffG (w n) (Q n) (X n) t h) U (𝓝 (diffG w₀ Q₀ X₀ t h)) :=
      (gl (tQ.add (tX.const_smul _))).sub (gl (tQ.add (tX.const_smul _)))
    have hT (n : ℕ) := (hE n).test _
      (diffG_range (fun i j => ((hE n).box₀ i j).trans_lt hc) (fun i j => ((hE n).box₁ i j).trans_lt hc)
        (hE n).base (hE n).step ht.1.le hh.1.le hl (w n)).1
      (diffG_range (fun i j => ((hE n).box₀ i j).trans_lt hc) (fun i j => ((hE n).box₁ i j).trans_lt hc)
        (hE n).base (hE n).step ht.1.le hh.1.le hl (w n)).2
    rw [←hv]
    constructor
    · have := (dl tQ hi₀ hd).add hz
      rw [add_zero] at this
      exact le_of_tendsto_of_tendsto (quad_limit iD hd) this (Eventually.of_forall fun n => (hT n).1)
    · have := (dl (tQ.add tX) hi₁ hd).add hz
      rw [add_zero] at this
      exact le_of_tendsto_of_tendsto (quad_limit iD' hd) this (Eventually.of_forall fun n => (hT n).2))
  have := ge_of_tendsto (trace_limit tX) (Eventually.of_forall fun n => (hX n).le)
  rw [hzero,Matrix.trace_zero] at this
  exact hε.not_ge this

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.edge_small
