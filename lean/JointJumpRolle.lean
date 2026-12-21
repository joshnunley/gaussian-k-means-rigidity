import JointJumpDerivative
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


/-- A stationary jump with the two limiting one-cell inequalities
on the conjugated tangent directions necessarily vanishes. -/
theorem jump_rolle (hw : ∀ i, 0 < w i) (hp : Inside P) (hq : Inside (P+X))
    (hP : P.PosSemidef) (hx : X.PosSemidef) (hb : B.PosDef) (hc : (B-a • X).PosDef)
    (he : G w (P+X) - G w P = B⁻¹*X*(B-a • X)⁻¹)
    (ht : ∀ t ∈ Set.Ioo (0 : ℝ) 1, let Z := tangent w (P+t • X) X
      Z.PosSemidef ∧ EndTest w P B Z ∧ EndTest w (P+X) (B-a • X) Z) :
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
  have h := ht t hm
  have hv := jump_strict hw hp hq hm hn hx.isHermitian rfl
    (hP.add (hx.smul hh.1)).isHermitian rfl h.1 hb hc hy
    (segment_pos hb hc hh) h.2.1 h.2.2
  exact (sub_pos.mpr hv).ne' hu

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.jump_rolle
