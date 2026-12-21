import JointGradientSlice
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


omit [DecidableEq ι] in
theorem pair_limit (hp : Tendsto p L (𝓝 P)) (hu : Tendsto u L (𝓝 X)) :
    Tendsto (fun s => pairing (p s) (u s)) L (𝓝 (pairing P X)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (entry_limit.mp hp i j).mul (entry_limit.mp hu i j)

omit [DecidableEq ι] in
theorem quad_limit (hp : Tendsto p L (𝓝 P)) (hu : Tendsto u L (𝓝 X)) :
    Tendsto (fun s => quadratic (p s) (u s)) L (𝓝 (quadratic P X)) := by
  have hm := ((hu.mul hp).mul hu).mul hp
  exact tendsto_finsetSum _ fun i _ => entry_limit.mp hm i i

omit [Fintype ι] [DecidableEq ι] in
theorem H_limit (hp : Tendsto p L (𝓝 P)) (hi : Inside P) (w : ι → ℝ) :
    Tendsto (fun s => H w (p s)) L (𝓝 (H w P)) := by
  apply entry_limit.mpr
  intro i j
  have hm := entry_limit.mp hp i j
  exact (tendsto_const_nhds.div
    (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hm.pow 2)))
    (sqrt_pos_of_pos (inner_pos (hi i j))).ne').const_mul (w i*w j)

omit [Fintype ι] [DecidableEq ι] in
theorem tangent_limit (hp : Tendsto p L (𝓝 P)) (hi : Inside P) (w : ι → ℝ)
    (hu : Tendsto u L (𝓝 X)) :
    Tendsto (fun s => tangent w (p s) (u s)) L (𝓝 (tangent w P X)) :=
  entry_limit.mpr fun i j => (entry_limit.mp (H_limit hp hi w) i j).mul (entry_limit.mp hu i j)

omit [DecidableEq ι] in
theorem stiffness_limit (hp : Tendsto p L (𝓝 P)) (hi : Inside P) (w : ι → ℝ)
    (hu : Tendsto u L (𝓝 X)) :
    Tendsto (fun s => stiffness w (p s) (u s)) L (𝓝 (stiffness w P X)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (entry_limit.mp (H_limit hp hi w) i j).mul ((entry_limit.mp hu i j).pow 2)

theorem soft_limit [L.NeBot] (hp : Tendsto p L (𝓝 P)) (hi : Inside P)
    (hb : Tendsto b' L (𝓝 B)) (hB : B.PosDef) (hz : Tendsto z' L (𝓝 Z))
    (he : Tendsto e L (𝓝 z)) (ht : ∀ᶠ s in L, SoftTest w (p s) (b' s) (z' s) (e s)) :
    SoftTest w P B Z z := by
  have hk := (hb.mul hz).mul hb
  exact le_of_tendsto_of_tendsto (stiffness_limit hp hi w hk)
    ((quad_limit (inv_limit hb hB.det_pos.ne') hk).add (he.mul (pair_limit hk hk))) ht

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.soft_limit
