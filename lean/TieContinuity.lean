import TieNormals

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {α : Type*} {L : Filter α}

theorem margin_limit {a c y : E} {a' c' y' : α → E}
    (ha : Tendsto a' L (𝓝 a)) (hc : Tendsto c' L (𝓝 c)) (hy : Tendsto y' L (𝓝 y)) :
    Tendsto (fun t => margin (a' t) (c' t) (y' t)) L (𝓝 (margin a c y)) :=
  ((ha.sub hc).inner hy).sub (((ha.norm.pow 2).sub (hc.norm.pow 2)).div_const 2)

theorem row_limit {a b c : E} {a' b' c' : α → E}
    {v w : ℝ} {v' w' : α → ℝ}
    (hab : a ≠ b) (ha : Tendsto a' L (𝓝 a)) (hb : Tendsto b' L (𝓝 b))
    (hc : Tendsto c' L (𝓝 c)) (hv : Tendsto v' L (𝓝 v)) (hw : Tendsto w' L (𝓝 w))
    (y : E) : Tendsto (fun t => rowSlack (a' t) (b' t) (c' t) (v' t) (w' t) y)
      L (𝓝 (rowSlack a b c v w y)) := by
  have h₀ : Tendsto (fun _ : α => y) L (𝓝 y) := tendsto_const_nhds
  have ht := ((hw.sub hv).sub (margin_limit ha hb h₀)).div ((ha.sub hb).norm.pow 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)))
  exact (margin_limit ha hc (h₀.add (ht.smul (ha.sub hb)))).add hv

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Finite ι]
  [L.IsCountablyGenerated] {A : ι → E} {A' : α → ι → E}
  {i j : ι} {v w : ℝ} {v' w' : α → ℝ}

/-- Vary both sites and offsets in a common ambient space. The only use
of nondegeneracy is that each limiting boundary is null. -/
theorem content_limit (hab : A i ≠ A j) (hr : RegularRows A i j v w)
    (ha : ∀ k, Tendsto (fun t => A' t k) L (𝓝 (A k)))
    (hv : Tendsto v' L (𝓝 v)) (hw : Tendsto w' L (𝓝 w)) :
    Tendsto (fun t => content (A' t) i j (v' t) (w' t)) L (𝓝 (content A i j v w)) := by
  apply Tendsto.div_const
  refine amount_limit (Eventually.of_forall fun _ => (cylinder_closed ..).measurableSet)
    (cylinder_closed ..).measurableSet ?_
  filter_upwards [hr] with y hy
  have he : ∀ᶠ t in L, ∀ k : Rival i j,
      0 ≤ rowSlack (A' t i) (A' t j) (A' t k.val) (v' t) (w' t) y ↔
      0 ≤ rowSlack (A i) (A j) (A k.val) v w y := by
    rw [eventually_all]
    intro k
    have hm := row_limit hab (ha i) (ha j) (ha k.val) hv hw y
    rcases lt_or_gt_of_ne (hy k) with h|h
    · filter_upwards [hm.eventually (gt_mem_nhds h)] with t ht
      exact iff_of_false (not_le.mpr ht) (not_le.mpr h)
    filter_upwards [hm.eventually (lt_mem_nhds h)] with t ht
    exact iff_of_true (le_of_lt ht) h.le
  exact he.mono fun _ ht => forall_congr' ht

theorem content_zero_limit (hinj : Function.Injective A) (hij : i ≠ j)
    (ha : ∀ k, Tendsto (fun t => A' t k) L (𝓝 (A k))) :
    Tendsto (fun t => content (A' t) i j 0 0) L (𝓝 (content A i j 0 0)) :=
  content_limit (hinj.ne hij) (regular_zero hinj hij) ha tendsto_const_nhds tendsto_const_nhds

theorem log_limit {s t z : ℝ} {s' t' : α → ℝ}
    (hinj : Function.Injective A) (hij : i ≠ j)
    (fac : ∀ r u, r ≠ u → Facet A r u)
    (ha : ∀ k, Tendsto (fun t => A' t k) L (𝓝 (A k)))
    (hs : Tendsto s' L (𝓝 s)) (ht : Tendsto t' L (𝓝 t))
    (hp : 0 < content A i j (z*t) ((1-z)*s)) :
    Tendsto (fun p => logPath (A' p) i j (s' p) (t' p) z) L (𝓝 (logPath A i j s t z)) :=
  (content_limit (hinj.ne hij) (regular_all hij fac _ _) ha (ht.const_mul z)
    (hs.const_mul (1-z))).log hp.ne'

end Lloyd.Geometry
#print axioms Lloyd.Geometry.content_zero_limit
#print axioms Lloyd.Geometry.log_limit
