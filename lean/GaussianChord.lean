import Tangent

open Set
noncomputable section
namespace Lloyd.Gauss

theorem chord_test {f : ℝ → ℝ} (hc : Continuous f) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hm : ∀ x y, f x + f y ≤ 2*f ((x+y)/2)) :
    ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t := by
  obtain ⟨m,hm',hb⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr
    (by norm_num : (0:ℝ) ≤ 1)) hc.continuousOn
  intro t ht
  apply le_trans _ (hb ht)
  rcases le_total m (1/2) with h|h
  · have h₂ : f m ≤ f (2*m) := hb (show 2*m ∈ Icc (0:ℝ) 1 from
      ⟨by linarith only [hm'.1],by linarith only [h]⟩)
    have hs := hm 0 (2*m)
    rw [show (0+2*m)/2=m by ring] at hs
    linarith only [hs,h₂,h₀]
  have h₂ : f m ≤ f (2*m-1) := hb (show 2*m-1 ∈ Icc (0:ℝ) 1 from
    ⟨by linarith only [h],by linarith only [hm'.2]⟩)
  have hs := hm 1 (2*m-1)
  rw [show (1+(2*m-1))/2=m by ring] at hs
  linarith only [hs,h₂,h₁]

/-- Passage from midpoint to full concavity, by minimizing the gap
to a chord and reflecting to the nearer endpoint. -/
theorem log_chord {f : ℝ → ℝ} (hc : Continuous f)
    (hm : ∀ x y, f x + f y ≤ 2*f ((x+y)/2)) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) f := by
  refine ⟨convex_Icc ..,?_⟩
  intro x _ y _ a b ha hb hab
  let g (t : ℝ) := f ((1-t)*x+t*y) - ((1-t)*f x+t*f y)
  have h (u v : ℝ) : g u + g v ≤ 2*g ((u+v)/2) := by
    unfold g
    have he := hm ((1-u)*x+u*y) ((1-v)*x+v*y)
    rw [show ((1-u)*x+u*y+((1-v)*x+v*y))/2=(1-(u+v)/2)*x+(u+v)/2*y by ring] at he
    linarith only [he]
  have hs := chord_test (f:=g) (by unfold g; fun_prop) (by simp [g]) (by simp [g]) h b
    ⟨hb,by linarith only [ha,hab]⟩
  unfold g at hs
  rw [show 1-b=a by linarith only [hab]] at hs
  exact sub_nonneg.mp hs

end Lloyd.Gauss
#print axioms Lloyd.Gauss.log_chord
