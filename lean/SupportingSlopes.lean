import Tangent
import GaussianChord

open Set Filter Topology
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face

theorem log_support {F : ℝ → ℝ} {d : ℝ} (hc : Continuous F) (hp : ∀ t, 0 < F t)
    (hmid : ∀ s t, F s * F t ≤ F ((s+t)/2)^2) (hd : HasDerivAt F d 0) (x : ℝ) :
    Real.log (F x) - Real.log (F 0) ≤ d / F 0 * x := by
  let H (t : ℝ) := Real.log (F (t*x))
  have hm : ConcaveOn ℝ (Icc (0:ℝ) 1) H := by
    refine log_chord ((hc.comp (continuous_id.mul continuous_const)).log
      (fun _ => (hp _).ne')) ?_
    intro a b
    unfold H
    rw [show (a+b)/2*x = (a*x+b*x)/2 by ring]
    have hl := Real.log_le_log (mul_pos (hp _) (hp _)) (hmid (a*x) (b*x))
    rwa [Real.log_mul (hp _).ne' (hp _).ne',Real.log_pow,Nat.cast_ofNat] at hl
  have ht : HasDerivAt H (d/F 0*x) 0 := by
    have he : HasDerivAt (fun u => Real.log (F u)) (d/F 0) (0*x) := by
      rw [zero_mul]
      exact hd.log (hp 0).ne'
    simpa only [H,Function.comp_def,one_mul] using he.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const x)
  obtain ⟨h,h'⟩ := concave_gap hm ht
  simpa only [H,one_mul,zero_mul] using h'.trans (sub_le_self _ h)

/-- Supporting tangents converge if the pointwise limit admits a differentiable
lower support touching at the base point. Only two fixed test offsets are
used for each neighborhood of the limiting slope. -/
theorem slope_squeeze {F : ℕ → ℝ → ℝ} {D : ℕ → ℝ} {P B : ℝ → ℝ} {b : ℝ}
    (hF : ∀ n x, F n x - F n 0 ≤ D n*x)
    (hlim : ∀ x, 0 < B x → Tendsto (fun n => F n x) atTop (𝓝 (P x)))
    (hpos : 0 < B 0) (hB : HasDerivAt B b 0)
    (hlo : ∀ x, 0 < B x → Real.log (B x) ≤ P x) (h₀ : Real.log (B 0) = P 0) :
    Tendsto D atTop (𝓝 (b / B 0)) := by
  have ht := hasDerivAt_iff_tendsto_slope_left_right.mp (hB.log hpos.ne')
  have he : ∀ᶠ x in 𝓝 (0:ℝ), 0 < B x := hB.continuousAt.eventually (lt_mem_nhds hpos)
  have hk (x a : ℝ) (hx : 0 < B x) (ha : a*x < Real.log (B x)-Real.log (B 0)) :
      ∀ᶠ n in atTop, a*x < D n*x := by
    rw [h₀] at ha
    have hh := ha.trans_le (sub_le_sub (hlo x hx) (le_refl (P 0)))
    filter_upwards [((hlim x hx).sub (hlim 0 hpos)).eventually (lt_mem_nhds hh)] with n hn
    exact lt_of_lt_of_le hn (hF n x)
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · obtain ⟨x,hx,hb,hs⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      ((he.filter_mono nhdsWithin_le_nhds).and (ht.2.eventually (lt_mem_nhds ha)))).exists
    change 0 < x at hx
    change a < slope _ _ _ at hs
    rw [slope_def_field,sub_zero] at hs
    exact (hk x a hb ((lt_div_iff₀ hx).mp hs)).mono fun n hn =>
      (mul_lt_mul_iff_left₀ hx).mp hn
  obtain ⟨x,hx,hb,hs⟩  := ((show ∀ᶠ x in 𝓝[<] (0:ℝ), x < 0 from self_mem_nhdsWithin).and
    ((he.filter_mono nhdsWithin_le_nhds).and (ht.1.eventually (gt_mem_nhds ha)))).exists
  change x < 0 at hx
  change slope _ _ _ < a at hs
  rw [slope_def_field,sub_zero] at hs
  exact (hk x a hb ((div_lt_iff_of_neg hx).mp hs)).mono fun n hn =>
    lt_of_not_ge fun h => (not_le_of_gt hn) (mul_le_mul_of_nonpos_right h hx.le)

theorem derivative_limit {F : ℕ → ℝ → ℝ} {D : ℕ → ℝ} {P B : ℝ → ℝ} {b : ℝ}
    (hc : ∀ n, Continuous (F n)) (hp : ∀ n x, 0 < F n x)
    (hm : ∀ n s t, F n s * F n t ≤ F n ((s+t)/2)^2) (hd : ∀ n, HasDerivAt (F n) (D n) 0)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (P x)))
    (hpos : 0 < B 0) (hB : HasDerivAt B b 0) (hlo : ∀ x, B x ≤ P x) (h₀ : B 0 = P 0) :
    Tendsto D atTop (𝓝 b) := by
  have hl := slope_squeeze (B:=B) (P:=fun x => Real.log (P x))
    (F:=fun n x => Real.log (F n x)) (D:=fun n => D n / F n 0)
    (fun n => log_support (hc n) (hp n) (hm n) (hd n))
    (fun x hx => (hlim x).log (hx.trans_le (hlo x)).ne') hpos hB
    (fun x hx => Real.log_le_log hx (hlo x)) (congrArg _ h₀)
  have h := hl.mul (hlim 0)
  simpa only [← h₀,div_mul_cancel₀ _ hpos.ne',div_mul_cancel₀ _ (hp _ _).ne'] using h

end Lloyd.Geometry
#print axioms Lloyd.Geometry.derivative_limit
