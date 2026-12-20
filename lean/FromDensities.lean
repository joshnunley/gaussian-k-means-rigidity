import Inverse
import Tangent
import FaceDeficit

/-!
# The face deficit from smooth one-dimensional inputs

Axis stores one observable gap density f and two partial derivatives
of the joint tie density F. The geometric interpretation of its
moments and the construction of the transverse sections are external.
No inverse derivative, endpoint identity, or midpoint bound is assumed.
-/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Lloyd.Face

structure Axis where
  D : Density
  v : ℝ → ℝ
  w : ℝ → ℝ
  deriv : ∀ s, 0 < s → HasDerivAt D.f (w s) s
  vanishes : Tendsto D.f atTop (𝓝 0)
  cv : Continuous v
  cw : Continuous w
  iv : IntegrableOn v (Ioi 0)
  iw : IntegrableOn w (Ioi 0)
  moment : IntegrableOn (fun s => s*D.f s) (Ioi 0)

namespace Axis

variable (A : Axis) (l : ℝ)

def κ (s : ℝ) := A.v s - A.w s - (2/l^2) * (s*A.D.f s)

def E := (2/l^2) * (∫ s in Ioi (0:ℝ), s*A.D.f s) - ∫ s in Ioi (0:ℝ), A.v s

theorem κcont : Continuous (A.κ l) :=
  (A.cv.sub A.cw).sub (continuous_const.mul (continuous_id.mul A.D.cont))

theorem κint : IntegrableOn (A.κ l) (Ioi 0) :=
  (A.iv.sub A.iw).sub (A.moment.const_mul (2/l^2))

theorem κidentity : A.D.f 0 - upper (A.κ l) 0 = A.E l := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    A.D.cont.continuousWithinAt A.deriv A.iw A.vanishes
  unfold upper κ E
  have hvw : Integrable (fun s => A.v s - A.w s) (volume.restrict (Ioi 0)) :=
    A.iv.sub A.iw
  rw [integral_sub hvw (A.moment.const_mul (2/l^2)),
    integral_sub A.iv A.iw, h, integral_const_mul]
  ring

theorem κderiv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (upper (A.κ l)) (-A.κ l s) s :=
  upper_deriv hs (A.κcont l).continuousOn
    fun _ ha => (A.κint l).mono_set (Ioi_subset_Ioi ha.le)

def pull : Tail where
  x := A.D.inverse
  f := A.D.f ∘ A.D.inverse
  K := upper (A.κ l) ∘ A.D.inverse
  slope := A.w ∘ A.D.inverse
  kappa := A.κ l ∘ A.D.inverse
  w := A.D.f 0
  E := A.E l
  x_pos _ hu := (A.D.inv_spec hu).1
  f_pos _ hu := A.D.pos _ (A.D.inv_spec hu).1.le
  dx _ hu := A.D.inv_deriv hu
  df u hu := (A.deriv _ (A.D.inv_spec hu).1).comp u (A.D.inv_deriv hu)
  dK u hu := by
    have h := (A.κderiv l (A.D.inv_spec hu).1).comp u (A.D.inv_deriv hu)
    simp only [neg_div, neg_mul_neg] at h
    exact h
  start := by
    have ht := (tendsto_integral_Ioi_zero (f := A.κ l) (μ := volume)
      A.D.inv_start).sub (A.vanishes.comp A.D.inv_start)
    rw [sub_zero] at ht
    exact ht
  face := A.D.cont.continuousAt.tendsto.comp
    (tendsto_nhdsWithin_iff.mp A.D.inv_end).1
  finish := by
    have h := (A.D.cont.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mp A.D.inv_end).1).sub
      ((upper_cont_zero (A.κcont l) (A.κint l)).comp A.D.inv_end)
    rw [A.κidentity] at h
    exact h

end Axis

/-- H(s,t,z) is the log transverse mass at fraction z along the
segment between matched gaps. F is the corresponding tie density. -/
structure SectionData (A B : Axis) (l : ℝ) where
  H : ℝ → ℝ → ℝ → ℝ
  continuous : ∀ z : ℝ, Continuous (fun p : ℝ × ℝ => H p.1 p.2 z)
  concave : ∀ s t, 0 < s → 0 < t → ConcaveOn ℝ (Icc (0:ℝ) 1) (H s t)
  factor : ∀ s t, 0 < s → 0 < t → ∃ (F : ℝ → ℝ) (c a : ℝ),
    F 0 = A.D.f s ∧ F 1 = B.D.f t ∧
    HasDerivAt F (t*A.v s-s*A.w s) 0 ∧
    ∀ z, H s t z = Real.log (F z) - c - a*z + (s+t)^2/(2*l^2)*z^2

namespace SectionData
variable {A B : Axis} {l : ℝ} (P : SectionData A B l)

def R (u : ℝ) := gap (P.H (A.D.inverse u) (B.D.inverse u))

theorem comparison (hl : 0 < l) :
    Comparison (A.pull l) (B.pull l) l P.R := by
  have h (u : ℝ) (hu : 0 < u) :
      0 ≤ P.R u ∧ Real.log ((B.pull l).f u / (A.pull l).f u) ≤
        slopeTerm (A.pull l) (B.pull l) u -
        ((A.pull l).x u - (B.pull l).x u)^2 / (2*l^2) - P.R u := by
    have hs := (A.D.inv_spec hu).1
    have ht := (B.D.inv_spec hu).1
    obtain ⟨F,c,a,h0,h1,hd,hh⟩ := P.factor _ _ hs ht
    have h := tangent (A.D.pos _ hs.le) (B.D.pos _ ht.le) hl
      (P.concave _ _ hs ht) h0 h1 hd hh
    have he (s : ℝ) : 2*s*A.D.f s/l^2 = (2/l^2)*(s*A.D.f s) := by ring
    rw [he] at h
    exact h
  exact ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩

theorem continuousR {u : ℝ} (hu : 0 < u) : ContinuousAt P.R u := by
  have h (z : ℝ) : ContinuousAt (fun v => P.H (A.D.inverse v) (B.D.inverse v) z) u :=
    (P.continuous z).continuousAt.comp
      ((A.D.inv_cont hu).prodMk_nhds (B.D.inv_cont hu))
  exact ((continuousAt_const.mul (h (1/2))).sub (h 0)).sub (h 1)

theorem integrable {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (remainder (A.pull l) (B.pull l) l P.R) (Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  refine continuousOn_of_forall_continuousAt fun u hu => ?_
  have h := ha.trans_le hu.1
  have xa : ContinuousAt (A.pull l).x u := A.D.inv_cont h
  have xb : ContinuousAt (B.pull l).x u := B.D.inv_cont h
  have fa : ContinuousAt (A.pull l).f u := A.D.cont.continuousAt.comp xa
  have fb : ContinuousAt (B.pull l).f u := B.D.cont.continuousAt.comp xb
  have hx := xa.div xb ((B.pull l).x_pos u h).ne'
  have hf := fa.div fb ((B.pull l).f_pos u h).ne'
  have hl := hf.log (div_pos ((A.pull l).f_pos u h) ((B.pull l).f_pos u h)).ne'
  exact hx.mul (((((xa.sub xb).pow 2).div_const _).add (P.continuousR h)).add
    ((hf.sub continuousAt_const).sub hl))

theorem deficit (Q : SectionData B A l) {a b : ℝ}
    (hl : 0 < l) (ha : 0 < a) (hab : a ≤ b)
    (hi : 0 < A.E l) (hj : 0 < B.E l) (hw : B.D.f 0 = A.D.f 0) :
    B.E l * (∫ u in a..b, remainder (A.pull l) (B.pull l) l P.R u)
      ≤ A.D.f 0 ^ 2 - A.E l * B.E l :=
  face_deficit (P.comparison hl) (Q.comparison hl) hi hj hw ha hab (P.integrable ha)

end SectionData
end Lloyd.Face

#print axioms Lloyd.Face.Axis.κidentity
#print axioms Lloyd.Face.SectionData.deficit
