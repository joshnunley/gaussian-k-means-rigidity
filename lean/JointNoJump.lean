import JointAdjacent
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Filter Topology
variable {f : ℝ → Matrix ι ι ℝ} {t : ℝ}
variable {X Y Z P Q R T : Matrix ι ι ℝ} {w : ι → ℝ}
variable {α : Type} {L : Filter α} {p b' z' u : α → Matrix ι ι ℝ} {e : α → ℝ}


/-- Along any converging family of adjacent cells with vanishing
one-cell errors, an interior limit with nonsingular covariances has
zero increment. No rank or support continuity hypothesis is used. -/
theorem no_jump [L.NeBot] {r : α → ℝ} (hw : ∀ i, 0 < w i)
    (hp : Tendsto p L (𝓝 P)) (hx : Tendsto u L (𝓝 X))
    (hb : Tendsto b' L (𝓝 B)) (ha : Tendsto r L (𝓝 a)) (he : Tendsto e L (𝓝 0))
    (hP : Inside P) (hQ : Inside (P+X)) (hB : B.PosDef) (hC : (B-a • X).PosDef)
    (h : ∀ᶠ i in L, Adjacent w (p i) (u i) (b' i) (r i) (e i)) : X = 0 := by
  have hc := hb.sub (ha.smul hx)
  have hm := psd_limit hp (h.mono fun _ hi => hi.base)
  have hn := psd_limit hx (h.mono fun _ hi => hi.step)
  refine jump_rolle hw hP hQ hm hn hB hC ?_ ?_
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((G_limit (hp.add hx) w).sub (G_limit hp w))
      (((inv_limit hb hB.det_pos.ne').mul hx).mul (inv_limit hc hC.det_pos.ne'))
      (h.mono fun _ hi => hi.stationary)
  intro t ht
  have hi : Inside (P+t • X) := by rw [line_mix];exact hP.mix hQ (Set.Ioo_subset_Icc_self ht)
  have ht' := tangent_limit (hp.add (hx.const_smul t)) hi w hx
  exact ⟨tangent_pos hP hQ hm hn ht w,
    (soft_limit hp hP hb hB ht' he (h.mono fun _ hh => (hh.test ht).1)).exact,
    (soft_limit (hp.add hx) hQ hc hC ht' he (h.mono fun _ hh => (hh.test ht).2)).exact⟩

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.no_jump
