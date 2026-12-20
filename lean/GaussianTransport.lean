import GaussianLine
import Mathlib.Tactic.Positivity

open Set Filter Topology MeasureTheory
noncomputable section
namespace Lloyd.Gauss

theorem jacobian {f g h a : ℝ} (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (he : f*g ≤ h^2) : a*f ≤ h*((1+a^2*f/g)/2) := by
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ a^2*f/g by positivity)
  have h₂ : a^2*f/g * (f*g) = (a*f)^2 := by field_simp
  rw [h₂] at h₁
  apply le_of_mul_le_mul_left _ hh
  linarith only [h₁,sq_nonneg (h-a*f)]

/-- Integral comparison in one dimension. We differentiate the two
tail masses, avoiding endpoint regularity of a change of variables. -/
theorem line_comparison {f g h : ℝ → ℝ} (F : Line f) (G : Line g) (H : Line h)
    (he : ∀ x y : ℝ, f x*g y ≤ h ((x+y)/2)^2) :
    mass f * mass g ≤ mass h ^ 2 := by
  let a := Real.sqrt (mass g / mass f)
  have ha : 0 < a := Real.sqrt_pos_of_pos (div_pos G.total F.total)
  have ha' : a^2 * mass f = mass g := by
    rw [Real.sq_sqrt (div_pos G.total F.total).le,div_mul_cancel₀ _ F.total.ne']
  obtain ⟨y,hy⟩ := F.transport G (sq_pos_of_pos ha) ha'
  let T (x : ℝ) := (x+y x)/2
  let R (x : ℝ) := tail h (T x) - a*tail f x
  have hr (x : ℝ) : HasDerivAt R
      (-h (T x)*((1+a^2*f x/g (y x))/2)-a*(-f x)) x :=
    ((H.deriv (T x)).comp x (((hasDerivAt_id' x).add (hy x)).div_const 2)).sub
      ((F.deriv x).const_mul a)
  have hanti : Antitone R := by
    refine antitone_of_deriv_nonpos (fun x => (hr x).differentiableAt) ?_
    intro x
    rw [(hr x).deriv]
    have hj := jacobian (a:=a) (F.pos x) (G.pos (y x)) (H.pos (T x)) (he x (y x))
    linarith only [hj]
  have h₀ (x : ℝ) : 0 ≤ R x := by
    have hb := ((Line.hi (f:=f)).const_mul (-a))
    rw [mul_zero] at hb
    apply le_of_tendsto hb
    filter_upwards [eventually_ge_atTop x] with t ht
    exact le_trans (by unfold R; linarith only [(H.interior (T t)).1]) (hanti ht)
  have hl : a*mass f ≤ mass h := by
    apply le_of_tendsto (F.lo.const_mul a)
    filter_upwards with t
    have he' := h₀ t
    unfold R at he'
    linarith only [he',(H.interior (T t)).2]
  have hu := pow_le_pow_left₀ (mul_pos ha F.total).le hl 2
  rw [mul_pow] at hu
  calc
    _ = a^2 * mass f ^ 2 := by rw [← ha']; ring
    _ ≤ _ := hu

end Lloyd.Gauss
#print axioms Lloyd.Gauss.line_comparison
