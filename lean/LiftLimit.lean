import FromDensities

/-!
# The equality case in the limit of smooth sections

Here a lift means a smooth approximating density and its derivatives.
The Gaussian construction uses logistic factors in the original space.
At the limit, a gap density need only be positive up to a possibly
finite endpoint. First bracket the two inverse tails. Use the joint
limits to force equality at each positive level. This proves equality
of the original densities, even if neither support was known in advance.
-/

open Set Filter Topology MeasureTheory
noncomputable section
namespace Lloyd.Face
namespace Profile
variable (D : Profile)

theorem anti : AntitoneOn D.tail (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _) D.tail_cont ?_ ?_
  · exact fun _ hs => (D.tail_deriv (interior_subset hs)).differentiableAt.differentiableWithinAt
  intro s hs
  have h : 0 < s := interior_subset hs
  rw [(D.tail_deriv h).deriv]
  exact neg_nonpos.mpr (div_nonneg (D.nonneg _ h.le) h.le)

theorem strict_inside {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : 0 < D.f t) :
    D.tail t < D.tail s := by
  have ha : StrictAntiOn D.tail (Icc s t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (D.tail_cont.mono (fun _ hx => hs.trans_le hx.1)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' := hs.trans hx.1
    rw [(D.tail_deriv hx').deriv]
    exact neg_neg_of_pos (div_pos (D.initial x t hx' hx.2 ht) hx')
  exact ha (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst

theorem positive_iff {s : ℝ} (hs : 0 < s) :
    0 < D.tail s ↔ 0 < D.f s := by
  constructor
  · intro h
    by_contra hn
    apply h.ne'
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have he : D.f t = 0 := le_antisymm
      (not_lt.mp (fun hp => hn (D.initial s t hs ht hp)))
      (D.nonneg t (lt_trans hs ht).le)
    rw [he, zero_div]
  · intro h
    obtain ⟨t,ht,ht'⟩ :=
      (eventually_mem_nhdsWithin (a := s) (s := Ioi s) |>.and
        ((D.cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (lt_mem_nhds h))).exists
    have hst : s < t := ht
    have ht0 : 0 ≤ D.tail t := by
      apply le_of_tendsto D.far
      filter_upwards [eventually_ge_atTop t] with x hx
      exact D.anti (hs.trans hst) ((hs.trans hst).trans_le hx) hx
    exact ht0.trans_lt (D.strict_inside hs hst ht')

theorem strict {s t : ℝ} (hs : 0 < s) (hst : s < t) (hp : 0 < D.f s) :
    D.tail t < D.tail s := by
  by_cases ht : 0 < D.f t
  · exact D.strict_inside hs hst ht
  · exact lt_of_le_of_lt (not_lt.mp (fun ha => ht ((D.positive_iff (hs.trans hst)).mp ha)))
      ((D.positive_iff hs).mpr hp)

theorem inverse_limit {u s : ℝ} (Ds : ℕ → Density)
    (hs : 0 < s) (hu : 0 < u) (he : D.tail s = u)
    (hc : ∀ t, 0 < t → Tendsto (fun n => (Ds n).tail t) atTop (𝓝 (D.tail t))) :
    Tendsto (fun p : ℕ × ℝ => (Ds p.1).inverse p.2) (atTop ×ˢ 𝓝 u) (𝓝 s) := by
  have hf := (D.positive_iff hs).mp (he.symm ▸ hu)
  refine Density.bracket (fun p : ℕ × ℝ => Ds p.1) Prod.snd D.tail hu hs
    tendsto_snd (fun t ht => (hc t ht).comp tendsto_fst) ?_ ?_
  · intro t ht hts
    rw [← he]
    exact D.strict ht hts (D.initial t s ht hts hf)
  · intro t hst
    rw [← he]
    exact D.strict hs hst hf

end Profile

/-- Smooth lifted data. There is no requirement of stationarity for
any finite n. The two limiting diagonals and the determinant test
refer to the original tuple. -/
structure Layers where
  A : ℕ → Axis
  B : ℕ → Axis
  l : ℕ → ℝ
  P : ∀ n, SectionData (A n) (B n) (l n)
  Q : ∀ n, SectionData (B n) (A n) (l n)
  length : ∀ n, 0 < l n
  posa : ∀ n, 0 < (A n).E (l n)
  posb : ∀ n, 0 < (B n).E (l n)
  matchw : ∀ n, (B n).D.f 0 = (A n).D.f 0
  Di : ℝ
  Dj : ℝ
  w : ℝ
  posi : 0 < Di
  posj : 0 < Dj
  limi : Tendsto (fun n => (A n).E (l n)) atTop (𝓝 Di)
  limj : Tendsto (fun n => (B n).E (l n)) atTop (𝓝 Dj)
  limw : Tendsto (fun n => (A n).D.f 0) atTop (𝓝 w)

namespace Layers
variable (U : Layers)
def lifts (htest : U.w^2 ≤ U.Di * U.Dj) : Lifts where
  A n := (U.A n).pull (U.l n)
  B n := (U.B n).pull (U.l n)
  l := U.l
  R n := (U.P n).R
  S n := (U.Q n).R
  comp n := (U.P n).comparison (U.length n)
  back n := (U.Q n).comparison (U.length n)
  posa := U.posa
  posb := U.posb
  matchw := U.matchw
  integrable n _ _ ha _ := (U.P n).integrable ha
  Di := U.Di
  Dj := U.Dj
  w := U.w
  posj := U.posj
  limi := U.limi
  limj := U.limj
  limw := U.limw
  test := htest

theorem tight_positive (htest : U.w^2 ≤ U.Di * U.Dj) : U.w^2 = U.Di*U.Dj ∧ 0 < U.w := by
  have he : U.w^2 = U.Di * U.Dj := (U.lifts htest).tight
  have h : 0 ≤ U.w := ge_of_tendsto U.limw
    (Eventually.of_forall fun n => (U.A n).D.pos0.le)
  have hh : 0 < U.w^2 := he.symm ▸ mul_pos U.posi U.posj
  exact ⟨he, lt_of_le_of_ne h (fun h0 => by rw [← h0] at hh; norm_num at hh)⟩
end Layers

/-- The data that come from convergence of the transverse contents.
The log masses are evaluated only where the limiting section has
positive mass, at the two ends of a segment and at its midpoint. -/
structure LimitPair (U : Layers) where
  f : Profile
  g : Profile
  d : ℝ
  H : ℝ → ℝ → ℝ → ℝ
  dpos : 0 < d
  limd : Tendsto U.l atTop (𝓝 d)
  ftail : ∀ a, 0 < a → Tendsto (fun n => (U.A n).D.tail a) atTop (𝓝 (f.tail a))
  gtail : ∀ a, 0 < a → Tendsto (fun n => (U.B n).D.tail a) atTop (𝓝 (g.tail a))
  fvalue : ∀ a, 0 < a → Tendsto (fun p : ℕ × ℝ => (U.A p.1).D.f p.2)
    (atTop ×ˢ 𝓝 a) (𝓝 (f.f a))
  gvalue : ∀ a, 0 < a → Tendsto (fun p : ℕ × ℝ => (U.B p.1).D.f p.2)
    (atTop ×ˢ 𝓝 a) (𝓝 (g.f a))
  content : ∀ a b, 0 < a → 0 < b → 0 < f.f a → 0 < g.f b →
    ∀ z : ℝ, z ∈ ({0, 1/2, 1} : Set ℝ) →
      Tendsto (fun p : ℕ × ℝ × ℝ => (U.P p.1).H p.2.1 p.2.2 z)
        (atTop ×ˢ 𝓝 (a,b)) (𝓝 (H a b z))

namespace LimitPair
variable {U : Layers} (D : LimitPair U)

/-- Equality at any matched pair, with no continuity requirement on
the limiting inverse beyond that proved by bracketing. -/
theorem matched (htest : U.w^2 ≤ U.Di * U.Dj) {u s t : ℝ} (hu : 0 < u) (hs : 0 < s) (ht : 0 < t)
    (he : D.f.tail s = u) (he' : D.g.tail t = u) :
    s = t ∧ D.f.f s = D.g.f t ∧ gap (D.H s t) = 0 := by
  have hf := (D.f.positive_iff hs).mp (he.symm ▸ hu)
  have hg := (D.g.positive_iff ht).mp (he'.symm ▸ hu)
  have hx := D.f.inverse_limit (fun n => (U.A n).D) hs hu he D.ftail
  have hy := D.g.inverse_limit (fun n => (U.B n).D) ht hu he' D.gtail
  have fi := (D.fvalue _ hs).comp (tendsto_fst.prodMk hx)
  have gi := (D.gvalue _ ht).comp (tendsto_fst.prodMk hy)
  have hh (z : ℝ) (hz : z ∈ ({0,1/2,1} : Set ℝ)) :=
    (D.content s t hs ht hf hg z hz).comp (tendsto_fst.prodMk (hx.prodMk_nhds hy))
  have hr : Tendsto (fun p : ℕ × ℝ => (U.P p.1).R p.2)
      (atTop ×ˢ 𝓝 u) (𝓝 (gap (D.H s t))) :=
    (((tendsto_const_nhds (x := (2:ℝ))).mul (hh (1/2) (by simp))).sub
      (hh 0 (by simp))).sub (hh 1 (by simp))
  have hp : 0 ≤ gap (D.H s t) := by
    apply ge_of_tendsto hr
    filter_upwards [(tendsto_snd (f := (atTop : Filter ℕ))).eventually
      (lt_mem_nhds hu)] with p h
    exact ((U.lifts htest).comp p.1).nonneg p.2 h
  have hl : Tendsto (fun p : ℕ × ℝ => U.l p.1) (atTop ×ˢ 𝓝 u) (𝓝 D.d) :=
    D.limd.comp tendsto_fst
  have hz := fi.div gi hg.ne'
  have hpsi := (hz.sub (tendsto_const_nhds (x := (1:ℝ)))).sub (hz.log (div_pos hf hg).ne')
  have hsq := ((hx.sub hy).pow 2).div
    ((tendsto_const_nhds (x := (2:ℝ))).mul (hl.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 D.dpos.ne'))
  exact (U.lifts htest).rigidity hu hs ht hf hg D.dpos hp
    ((hx.div hy ht.ne').mul ((hsq.add hr).add hpsi))

theorem equal_at (htest : U.w^2 ≤ U.Di * U.Dj) {s : ℝ} (hs : 0 < s) (hp : 0 < D.f.f s) :
    D.f.f s = D.g.f s ∧ gap (D.H s s) = 0 := by
  have hu := (D.f.positive_iff hs).mpr hp
  obtain ⟨t,ht,he⟩ := D.g.solution hu
  obtain ⟨rfl,h⟩ := D.matched htest hu hs ht rfl he
  exact h

theorem equal_on (htest : U.w^2 ≤ U.Di * U.Dj) : EqOn D.f.f D.g.f (Ioi 0) := by
  intro s hs
  by_cases hf : 0 < D.f.f s
  · exact (D.equal_at htest hs hf).1
  by_cases hg : 0 < D.g.f s
  · have hu := (D.g.positive_iff hs).mpr hg
    obtain ⟨t,ht,he⟩ := D.f.solution hu
    obtain ⟨rfl,h,h'⟩ := D.matched htest hu ht hs he rfl
    exact h
  · exact le_antisymm ((not_lt.mp hf).trans (D.g.nonneg _ (le_of_lt hs)))
      ((not_lt.mp hg).trans (D.f.nonneg _ (le_of_lt hs)))

theorem mass (htest : U.w^2 ≤ U.Di * U.Dj) :
    (∫ s in Ioi (0:ℝ), D.f.f s) = ∫ s in Ioi (0:ℝ), D.g.f s :=
  setIntegral_congr_fun measurableSet_Ioi (D.equal_on htest)

end LimitPair
end Lloyd.Face

#print axioms Lloyd.Face.Layers.tight_positive
#print axioms Lloyd.Face.LimitPair.matched
#print axioms Lloyd.Face.LimitPair.mass
