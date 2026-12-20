import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quantitative deficit for a pair of inverse gap tails

The coordinates below have *already* been pulled back to the common
singular-tail parameter u.  Thus x(u) = s, f(u) is the density at s,
slope(u) is the original density derivative at s, and K(u) is the
integral of kappa from s to infinity.  No value at u=0 is used.

The Gaussian application must supply the tail parametrizations, the
midpoint inequality in each direction and the endpoint identities.
This file proves the balance-function argument, including the derivative,
the two limiting steps and the integral remainder.
-/

open Filter Set Topology MeasureTheory
noncomputable section
namespace Lloyd.Face

structure Tail where
  x : ℝ → ℝ
  f : ℝ → ℝ
  K : ℝ → ℝ
  slope : ℝ → ℝ
  kappa : ℝ → ℝ
  w : ℝ
  E : ℝ
  x_pos : ∀ u, 0 < u → 0 < x u
  f_pos : ∀ u, 0 < u → 0 < f u
  dx : ∀ u, 0 < u → HasDerivAt x (-x u / f u) u
  df : ∀ u, 0 < u → HasDerivAt f (slope u * (-x u / f u)) u
  dK : ∀ u, 0 < u → HasDerivAt K (kappa u * (x u / f u)) u
  start : Tendsto (fun u => K u - f u) (𝓝[>] (0 : ℝ)) (𝓝 0)
  face : Tendsto f atTop (𝓝 w)
  finish : Tendsto (fun u => f u - K u) atTop (𝓝 E)

def psi (z : ℝ) := z - 1 - Real.log z

def balance (A B : Tail) (u : ℝ) :=
  A.K u + A.f u * (A.x u / B.x u - 1)

def slopeTerm (A B : Tail) (u : ℝ) :=
  ((B.x u - A.x u) * A.slope u + B.x u * A.kappa u) / A.f u

def speed (A B : Tail) (u : ℝ) :=
  A.x u / B.x u * (slopeTerm A B u - 1 + A.f u / B.f u)

def remainder (A B : Tail) (l : ℝ) (R : ℝ → ℝ) (u : ℝ) :=
  A.x u / B.x u *
    ((A.x u - B.x u)^2 / (2*l^2) + R u + psi (A.f u / B.f u))

/-- The two directed midpoint inequalities need not use the same remainder. -/
structure Comparison (A B : Tail) (l : ℝ) (R : ℝ → ℝ) : Prop where
  nonneg : ∀ u, 0 < u → 0 ≤ R u
  tangent : ∀ u, 0 < u →
    Real.log (B.f u / A.f u) ≤
      slopeTerm A B u - (A.x u - B.x u)^2 / (2*l^2) - R u

theorem balance_deriv (A B : Tail) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (balance A B) (speed A B u) u := by
  have h := (A.dK u hu).add ((A.df u hu).mul
    (((A.dx u hu).div (B.dx u hu) (B.x_pos u hu).ne').sub_const 1))
  have h1 := (A.f_pos u hu).ne'
  have h2 := (B.f_pos u hu).ne'
  have h3 := (B.x_pos u hu).ne'
  convert h using 1 <;> try rfl
  simp only [speed, slopeTerm, Pi.div_apply]
  field_simp
  ring

theorem remainder_bounds {A B : Tail} {l : ℝ} {R : ℝ → ℝ}
    (h : Comparison A B l R) {u : ℝ} (hu : 0 < u) :
    0 ≤ remainder A B l R u ∧ remainder A B l R u ≤ speed A B u := by
  have hx := (A.x_pos u hu).le
  have hy := (B.x_pos u hu).le
  have hp := A.f_pos u hu
  have hq := B.f_pos u hu
  have ps : 0 ≤ psi (A.f u / B.f u) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hp hq))
  have hlog := h.tangent u hu
  rw [Real.log_div hq.ne' hp.ne'] at hlog
  constructor
  · exact mul_nonneg (div_nonneg hx hy)
      (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (by positivity))
        (h.nonneg u hu)) ps)
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg hx hy)
    rw [psi, Real.log_div hp.ne' hq.ne']
    linarith

theorem balance_mono {A B : Tail} {l : ℝ} {R : ℝ → ℝ}
    (h : Comparison A B l R) :
    MonotoneOn (balance A B) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact continuousOn_of_forall_continuousAt fun _ hu =>
      (balance_deriv A B hu).continuousAt
  · exact fun _ hu => (balance_deriv A B (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hp : 0 < u := interior_subset hu
    rw [(balance_deriv A B hp).deriv]
    exact (remainder_bounds h hp).1.trans (remainder_bounds h hp).2

theorem balance_nonneg {A B : Tail} {l : ℝ} {R : ℝ → ℝ}
    (h : Comparison A B l R) {b : ℝ} (hb : 0 < b) :
    0 ≤ balance A B b := by
  apply le_of_tendsto A.start
  filter_upwards [Ioc_mem_nhdsGT hb] with u hu
  have ht := mul_nonneg (A.f_pos u hu.1).le
    (div_nonneg (A.x_pos u hu.1).le (B.x_pos u hu.1).le)
  apply le_trans _ (balance_mono h hu.1 hb hu.2)
  unfold balance
  linarith

/-- The canceled product has a finite limit even if the two ratios do not. -/
theorem product_limit {A B : Tail} {l : ℝ} {R S : ℝ → ℝ}
    (h : Comparison A B l R) (h' : Comparison B A l S)
    (ha : 0 < A.E) (hb : 0 < B.E) {b : ℝ} (hb' : 0 < b) :
    (balance A B b + A.E) * (balance B A b + B.E) ≤ A.w * B.w := by
  have ta := (tendsto_const_nhds (x := balance A B b)).add A.finish
  have tb := (tendsto_const_nhds (x := balance B A b)).add B.finish
  have pa : 0 < balance A B b + A.E := add_pos_of_nonneg_of_pos (balance_nonneg h hb') ha
  have pb : 0 < balance B A b + B.E := add_pos_of_nonneg_of_pos (balance_nonneg h' hb') hb
  apply le_of_tendsto_of_tendsto (ta.mul tb) (A.face.mul B.face)
  filter_upwards [eventually_ge_atTop b, ta.eventually (lt_mem_nhds pa),
    tb.eventually (lt_mem_nhds pb)] with u hu hau hbu
  have hu' := hb'.trans_le hu
  have h1 := balance_mono h hb' hu' hu
  have h2 := balance_mono h' hb' hu' hu
  unfold balance at h1 h2
  have xa := (A.x_pos u hu').ne'
  have xb := (B.x_pos u hu').ne'
  have ha' : balance A B b + (A.f u - A.K u) ≤ A.f u * (A.x u / B.x u) := by
    unfold balance
    linarith
  have hb'' : balance B A b + (B.f u - B.K u) ≤ B.f u * (B.x u / A.x u) := by
    unfold balance
    linarith
  have pu : 0 ≤ balance A B b + (A.f u - A.K u) := le_of_lt hau
  have pv : 0 ≤ balance B A b + (B.f u - B.K u) := le_of_lt hbu
  exact (mul_le_mul ha' hb'' pv (pu.trans ha')).trans (le_of_eq (by
    field_simp))

/-- The compact-interval deficit inequality in the paper. -/
theorem face_deficit {A B : Tail} {l a b : ℝ} {R S : ℝ → ℝ}
    (h : Comparison A B l R) (h' : Comparison B A l S)
    (ha : 0 < A.E) (hb : 0 < B.E) (hw : B.w = A.w)
    (ha' : 0 < a) (hab : a ≤ b)
    (hint : IntegrableOn (remainder A B l R) (Icc a b)) :
    B.E * (∫ u in a..b, remainder A B l R u) ≤ A.w^2 - A.E * B.E := by
  have hpos := ha'.trans_le hab
  have hprod := product_limit h h' ha hb hpos
  rw [hw, ← sq] at hprod
  have hcont : ContinuousOn (balance A B) (Icc a b) :=
    continuousOn_of_forall_continuousAt fun _ hu =>
      (balance_deriv A B (ha'.trans_le hu.1)).continuousAt
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g' := speed A B) hab hcont
    (fun _ hu => (balance_deriv A B (ha'.trans hu.1)).hasDerivWithinAt)
    hint (fun _ hu => (remainder_bounds h (ha'.trans hu.1)).2)
  have hi' : (∫ u in a..b, remainder A B l R u) ≤ balance A B b :=
    hi.trans (sub_le_self _ (balance_nonneg h ha'))
  have hcross := mul_nonneg
    (add_nonneg (balance_nonneg h hpos) ha.le) (balance_nonneg h' hpos)
  linarith [mul_le_mul_of_nonneg_left hi' hb.le]


/-- A nonnegative compact-interval deficit tending to zero cannot have a
positive, continuously approached limit at even a single interior point.
This elementary version needs no interchange of an integral with a limit. -/
theorem no_positive_limit {g : ℕ → ℝ → ℝ} {cost : ℕ → ℝ}
    {u value : ℝ}
    (hg : Tendsto (fun p : ℕ × ℝ => g p.1 p.2) (atTop ×ˢ 𝓝 u) (𝓝 value))
    (hc : Tendsto cost atTop (𝓝 0))
    (hint : ∀ n b, u ≤ b → IntegrableOn (g n) (Icc u b))
    (bound : ∀ n b, u ≤ b → (∫ v in u..b, g n v) ≤ cost n) :
    value ≤ 0 := by
  by_contra! hp
  have hv : value / 2 < value := by linarith
  obtain ⟨P, hP, Q, hQ, rect⟩ := eventually_prod_iff.mp (hg.eventually (lt_mem_nhds hv))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (show {v | Q v} ∈ 𝓝 u from hQ)
  let b := u + δ / 2
  have hub : u < b := by unfold b; linarith
  have hb : ∀ v ∈ Icc u b, Q v := by
    intro v hv'
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv'.1)]
    have := hv'.2
    unfold b at this
    linarith
  have hc' : (b - u) * (value / 2) ≤ 0 := by
    apply ge_of_tendsto hc
    filter_upwards [hP] with n hn
    have hge : ∀ v ∈ Icc u b, value / 2 ≤ g n v :=
      fun v h => (show value / 2 < g n v from rect hn (hb v h)).le
    have hm := intervalIntegral.integral_mono_on hub.le
      (intervalIntegrable_const (μ := volume))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hub.le).mpr (hint n b hub.le)) hge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm.trans (bound n b hub.le)
  exact (not_lt_of_ge hc') (mul_pos (sub_pos.mpr hub) (half_pos hp))

/-- Everything needed from a sequence of lifted faces. The lifts need not
be centroidal. The limiting two-site test is imposed only at the limit. -/
structure Lifts where
  A : ℕ → Tail
  B : ℕ → Tail
  l : ℕ → ℝ
  R : ℕ → ℝ → ℝ
  S : ℕ → ℝ → ℝ
  comp : ∀ n, Comparison (A n) (B n) (l n) (R n)
  back : ∀ n, Comparison (B n) (A n) (l n) (S n)
  posa : ∀ n, 0 < (A n).E
  posb : ∀ n, 0 < (B n).E
  matchw : ∀ n, (B n).w = (A n).w
  integrable : ∀ n a b, 0 < a → a ≤ b →
    IntegrableOn (remainder (A n) (B n) (l n) (R n)) (Icc a b)
  Di : ℝ
  Dj : ℝ
  w : ℝ
  posj : 0 < Dj
  limi : Tendsto (fun n => (A n).E) atTop (𝓝 Di)
  limj : Tendsto (fun n => (B n).E) atTop (𝓝 Dj)
  limw : Tendsto (fun n => (A n).w) atTop (𝓝 w)
  test : w^2 ≤ Di * Dj

namespace Lifts

def cost (T : Lifts) (n : ℕ) :=
  (T.A n).w^2 - (T.A n).E * (T.B n).E

theorem cost_nonneg (T : Lifts) (n : ℕ) : 0 ≤ T.cost n := by
  have h := face_deficit (T.comp n) (T.back n) (T.posa n) (T.posb n) (T.matchw n)
    (show (0 : ℝ) < 1 by norm_num) le_rfl
    (T.integrable n 1 1 (by norm_num) le_rfl)
  simpa [cost] using h

theorem tight (T : Lifts) : T.w^2 = T.Di * T.Dj := by
  apply le_antisymm T.test
  have hc : Tendsto T.cost atTop (𝓝 (T.w^2 - T.Di * T.Dj)) :=
    (T.limw.pow 2).sub (T.limi.mul T.limj)
  exact sub_nonneg.mp (ge_of_tendsto hc (Eventually.of_forall T.cost_nonneg))

theorem cost_zero (T : Lifts) : Tendsto T.cost atTop (𝓝 0) := by
  have hc : Tendsto T.cost atTop (𝓝 (T.w^2 - T.Di * T.Dj)) :=
    (T.limw.pow 2).sub (T.limi.mul T.limj)
  simpa only [T.tight, sub_self] using hc

/-- Rigidity of *all three* summands.  At the given parameter the variables
x,y,f,g and the midpoint remainder are the unlifted values. -/
theorem rigidity (T : Lifts) {u x y f g l R : ℝ}
    (hu : 0 < u) (hx : 0 < x) (hy : 0 < y) (hf : 0 < f) (hg : 0 < g)
    (hl : 0 < l) (hr : 0 ≤ R)
    (hlim : Tendsto (fun p : ℕ × ℝ =>
        remainder (T.A p.1) (T.B p.1) (T.l p.1) (T.R p.1) p.2)
      (atTop ×ˢ 𝓝 u) (𝓝 (x/y * ((x-y)^2 / (2*l^2) + R + psi (f/g))))) :
    x = y ∧ f = g ∧ R = 0 := by
  let G (n : ℕ) (t : ℝ) := remainder (T.A n) (T.B n) (T.l n) (T.R n) t
  have hcost : Tendsto (fun n => T.cost n / (T.B n).E) atTop (𝓝 0) := by
    have hzero := T.cost_zero.div T.limj T.posj.ne'
    rw [zero_div] at hzero
    exact hzero
  have hb : ∀ n b, u ≤ b → (∫ t in u..b, G n t) ≤ T.cost n / (T.B n).E := by
    intro n b hub
    apply (le_div_iff₀ (T.posb n)).mpr
    rw [mul_comm]
    exact face_deficit (T.comp n) (T.back n) (T.posa n) (T.posb n)
      (T.matchw n) hu hub (T.integrable n u b hu hub)
  have h := no_positive_limit (g := G) hlim hcost
    (fun n b hub => T.integrable n u b hu hub) hb
  have hz : (x-y)^2/(2*l^2) + R + psi (f/g) ≤ 0 :=
    nonpos_of_mul_nonpos_right h (div_pos hx hy)
  have hq := div_pos hf hg
  have hp : 0 ≤ psi (f/g) := sub_nonneg.mpr (Real.log_le_sub_one_of_pos hq)
  have hd : 0 < 2*l^2 := by positivity
  have hd' := div_nonneg (sq_nonneg (x-y)) hd.le
  refine ⟨?_, ?_, by linarith⟩
  · by_contra hne
    have hpos := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hd
    linarith
  · by_contra hne
    have hne' : f/g ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hg.ne').mp h1)
    have hpos : 0 < psi (f/g) := sub_pos.mpr (Real.log_lt_sub_one_of_pos hq hne')
    linarith

end Lifts

end Lloyd.Face
#print axioms Lloyd.Face.face_deficit
#print axioms Lloyd.Face.Lifts.rigidity
