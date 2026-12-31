import JointTriple
import JointConvex
/-! The sharp estimate for three labels at every target of the region. -/
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

section
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R S : ℕ → ι → E} {N : ℕ} {s : ι → ℝ}

/-- Reversing the direction of some labels. -/
def turn (s : ι → ℝ) (R : ℕ → ι → E) (n : ℕ) (i : ι) : E := s i • R n i

theorem gram_turn (s : ι → ℝ) (R : ℕ → ι → E) (n : ℕ) (i j : ι) :
    gram (turn s R) n i j = s i*s j*gram R n i j := by
  rw [gram,gram,mul_sum]
  exact sum_congr rfl fun k _ => by rw [turn,turn,real_inner_smul_left,real_inner_smul_right]; ring

theorem gain_turn (hs : ∀ i, s i*s i = 1) (R S : ℕ → ι → E) (i : ι) :
    gain (turn s R) (turn s S) N i = gain R S N i :=
  sum_congr rfl fun k _ => by
    rw [turn,turn,real_inner_smul_left,real_inner_smul_right,←mul_assoc,hs,one_mul]

theorem norm_turn (hs : ∀ i, s i*s i = 1) (R : ℕ → ι → E) (n : ℕ) (i : ι) : ‖turn s R n i‖^2 = ‖R n i‖^2 := by
  rw [turn,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq (s i),hs,one_mul]

theorem Blocks.turn (a : Blocks R S N) (hs : ∀ i, s i*s i = 1) :
    Blocks (Joint.turn s R) (Joint.turn s S) N := by
  refine ⟨fun n hn i => by rw [Joint.turn,a.pad n hn,smul_zero],fun i => ?_,fun n hn i j => ?_⟩
  · rw [mass,gram_turn,hs,one_mul]; exact a.unit i
  · have h₁ : (s i*s j)*(s i*s j) = 1 := by linear_combination s j*s j*hs i+hs j
    rw [gram_turn,gram_turn,K_sign h₁,K_sign h₁,←mul_sub,←a.kernel n hn,Joint.turn,Joint.turn,
      real_inner_smul_left,real_inner_smul_right]; ring
end

/-- Numbers behind the final constant. -/
theorem triple_numbers {z Δ t e : ℝ} (hz : 0 < z) (hΔ : 0 < Δ) (ht : 0 ≤ t) (htΔ : t ≤ 2*Δ) (he : 0 < e)
    (h : e ≤ (z/10^6)^2*Δ^3 → t/2 ≤ 1200*√(e/Δ)/z) : t^2*Δ ≤ (10^7/z)^2*e := by
  rcases le_or_gt e ((z/10^6)^2*Δ^3) with h₁|h₁
  · have h₂ := pow_le_pow_left₀ (by positivity) (h h₁) 2
    have h₃ : (1200*√(e/Δ)/z)^2 = 1200^2*(e/Δ)/z^2 := by
      rw [div_pow,mul_pow,sq_sqrt (by positivity)]
    rw [h₃] at h₂
    have h₄ : t^2*Δ ≤ 4*(1200^2*(e/Δ)/z^2)*Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ.le
    refine h₄.trans ?_
    have e₁ : 4*(1200^2*(e/Δ)/z^2)*Δ = 4*1200^2/z^2*e := by field_simp
    have e₂ : (10^7/z)^2*e = 10^14/z^2*e := by rw [div_pow]; norm_num
    rw [e₁,e₂]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg z)) he.le
  · have h₂ : t^2*Δ ≤ 4*Δ^3 := by
      have := pow_le_pow_left₀ ht htΔ 2
      nlinarith
    have e₁ : (10^7/z)^2*e = 100*((10^6/z)^2*e) := by ring
    have h₃ : Δ^3 ≤ (10^6/z)^2*e := by
      have h₄ := mul_le_mul_of_nonneg_left h₁.le (sq_nonneg (10^6/z))
      refine le_trans (le_of_eq ?_) h₄
      field_simp
    have : 0 ≤ (10^6/z)^2*e := by positivity
    rw [e₁]; linarith

/-- **Three fits, block form.** The product of the gaps of the absolute Gram entries is at most a
constant times the deficit. -/
theorem triple_region {z₀ : ℝ} (hz₀ : 0 < z₀) : ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ {ι : Type} [Fintype ι]
    (P : ι → ι → ℝ) (ε : ℝ), 0 < ε → ε ≤ ε₀ → Region P (fun _ => M-ε) → ∀ i j l,
      z₀ ≤ |P j l| → |P j l| ≤ |P i l| → |P i l| ≤ |P i j| →
        (|P i j|-|P j l|)*(|P i l|-|P j l|)^2 ≤ C*ε := by
  have hD := D_zero_pos
  let h₀ := z₀/20000
  have hh₀ : 0 < h₀ := by positivity
  let C₀ := 6528/D 0+208
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨40/z₀*(2*(10^7/(z₀/2))^2*C₀),by positivity,min 1 (D 0*h₀^6/128),by positivity,
    fun {ι} _ P ε hε hε₀ hP i j l h₁ h₂ h₃ => ?_⟩
  have hε₁ : ε ≤ 1 := hε₀.trans (min_le_left _ _)
  have hε₂ : ε ≤ D 0*h₀^6/128 := hε₀.trans (min_le_right _ _)
  have hu := hP.unit
  have hb : |P i j| ≤ 1 := hu.bound i j
  have hz₁ : z₀ ≤ 1 := by linarith
  let t := |P i l|-|P j l|
  have ht₀ : 0 ≤ t := sub_nonneg.mpr h₂
  rcases ht₀.eq_or_lt with ht|ht
  · change _*t^2 ≤ _
    rw [←ht]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]; positivity
  have : Nonempty ι := ⟨i⟩
  let Δ₀ := min (|P i j|-|P j l|) (z₀/40)
  have hΔ₀ : 0 < Δ₀ := lt_min (by simp only [t] at ht; linarith) (by positivity)
  have hΔ₁ : Δ₀ ≤ |P i j|-|P j l| := min_le_left _ _
  have hΔ₂ : Δ₀ ≤ z₀/40 := min_le_right _ _
  let h := min (min (ε^2) h₀) (min (t/8) (Δ₀/8))
  have hh : 0 < h := by positivity
  have hhε : h ≤ ε^2 := (min_le_left _ _).trans (min_le_left _ _)
  have hhh : h ≤ h₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hht : h ≤ t/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hhΔ : h ≤ Δ₀/8 := (min_le_right _ _).trans (min_le_right _ _)
  have hε₃ : ε^2 ≤ ε := by nlinarith
  obtain ⟨r,N,R,S,a,hg,hz,hm⟩ := hP.fine h hh
  have hdef (p : ι) : M-gain R S N p ≤ 2*ε := by
    have h₄ : M-ε-gain R S N p ≤ h := hz p
    linarith
  have hang := angles_of_blocks a hu hh₀ (show h₀ ≤ 1 by simp only [h₀]; linarith)
    (fun p q => (hg p q).trans hhh) (fun p => (hdef p).trans (by linarith))
  have hη : 12*(41*h₀) ≤ z₀/40 := by simp only [h₀]; linarith
  have hsym := hu.sym
  have ht₁ : t ≤ z₀/40 := by
    have h₄ := (hang j l i).1
    rw [hsym j i,min_eq_right h₃] at h₄
    simp only [t]; linarith
  have hph : phase (P i j) = phase (P i l)*phase (P j l) := by
    have h₄ := (hang i j l).2 (by
      rw [hsym l j,min_eq_right h₂]; linarith)
    rwa [hsym l j] at h₄
  let s : ι → ℝ := fun p => phase (P p l)
  have hs (p : ι) : s p*s p = 1 := by
    simp only [s,phase]; split_ifs <;> norm_num
  have hsa (p : ι) : |s p| = 1 := abs_phase _
  have hsl : s l = 1 := by simp only [s,hu.diag]; norm_num [phase]
  have hpa (x : ℝ) : phase x*x = |x| := phase_mul x
  have hG (p q : ι) (hpq : s p*s q*P p q = |P p q|) : |gram (turn s R) N p q-(|P p q|)| ≤ h := by
    rw [gram_turn,←hpq,←mul_sub,abs_mul,abs_mul,hsa,hsa,one_mul,one_mul]; exact hg p q
  have g₁ := abs_le.mp (hG i j (by rw [show s i*s j = phase (P i j) from hph.symm]; exact hpa _))
  have g₂ := abs_le.mp (hG i l (by rw [hsl,mul_one]; exact hpa _))
  have g₃ := abs_le.mp (hG j l (by rw [hsl,mul_one]; exact hpa _))
  have a' := a.turn hs
  have hm' : ∀ k p, ‖turn s R k p‖^2 ≤ h := fun k p => by rw [norm_turn hs]; exact hm k p
  have hmis (p : ι) : ∑ n ∈ range N, mismatch (turn s R) (turn s S) p n^2 ≤ 4*ε/D 0 := by
    have h₄ := a'.mismatch_cost p
    rw [gain_turn hs] at h₄
    rw [le_div_iff₀ hD]
    linarith [hdef p]
  have hsq : √h ≤ ε := sqrt_le_iff.mpr ⟨hε.le,hhε⟩
  have hC : 544*(3*(4*ε/D 0))+208*ε = C₀*ε := by simp only [C₀]; ring
  have key := triple_numbers (z := z₀/2) (Δ := Δ₀/2) (t := t) (e := C₀*ε) (by positivity) (by positivity) ht₀
    (by simp only [t] at ht₁ ⊢; rw [mul_div_cancel₀ _ two_ne_zero]; exact le_min (by linarith) ht₁)
    (by positivity) fun he => by
      have h₄ := a'.triple (i := i) (j := j) (l := l) (z := z₀/2) (Δ := Δ₀/2) (e := C₀*ε) hm' hh
        (by linarith) (by rw [←hC]; linarith [hmis i,hmis j,hmis l]) (by positivity) (by linarith)
        (by positivity) (by linarith) (by linarith) (by simp only [t] at hht; linarith) he
      simp only [t] at hht ⊢
      linarith
  have hX : |P i j|-|P j l| ≤ 40/z₀*Δ₀ := by
    rcases min_choice (|P i j|-|P j l|) (z₀/40) with h₄|h₄
    · simp only [Δ₀]; rw [h₄]
      refine le_mul_of_one_le_left (by simp only [t] at ht; linarith) ?_
      rw [le_div_iff₀ hz₀]; linarith
    · simp only [Δ₀]; rw [h₄]
      rw [show 40/z₀*(z₀/40) = 1 by field_simp]; linarith
  calc _ ≤ 40/z₀*Δ₀*t^2 := mul_le_mul_of_nonneg_right hX (sq_nonneg _)
    _ = 40/z₀*(2*(t^2*(Δ₀/2))) := by ring
    _ ≤ 40/z₀*(2*((10^7/(z₀/2))^2*(C₀*ε))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key zero_le_two) (by positivity)
    _ = _ := by ring

end Lloyd.Joint
#print axioms Lloyd.Joint.triple_region
