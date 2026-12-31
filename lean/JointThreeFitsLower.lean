import JointTripleRegion
/-! The sharp estimate for three fits in terms of absolute sign correlations. -/
open Finset Real Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

theorem K_abs (x : ℝ) : |K x| = K |x| := by
  have hn {y : ℝ} (hy : 0 ≤ y) : 0 ≤ K y := by have := K_monotone hy; rwa [K_zero] at this
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (hn h)]
  · have h₁ := hn (neg_nonneg.mpr h)
    rw [K_odd] at h₁
    rw [abs_of_nonpos h,K_odd,abs_of_nonpos (neg_nonneg.mp h₁)]

theorem K_self {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : K x ≤ x := by
  have h := mul_le_sin (arcsin_nonneg.mpr hx) (arcsin_le_pi_div_two x)
  rwa [sin_arcsin (by linarith) hx'] at h

theorem K_order {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : K x ≤ K y) : x ≤ y := by
  by_contra! hc
  have h₁ := K_strong hy hx
  have h₂ : 0 < scaleK*(y-x)^2 := mul_pos scaleK_pos (by nlinarith)
  nlinarith

theorem K_top {b : ℝ} (hb : b < 1) : ∃ c, 0 < c ∧ c < 1 ∧ b < K c := by
  have h : ∀ᶠ c in 𝓝[<] (1:ℝ), b < K c :=
    (K_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (by rwa [K_one])
  have h₁ : ∀ᶠ c in 𝓝[<] (1:ℝ), c ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨c,hc,hc'⟩ := (h.and h₁).exists
  exact ⟨c,hc'.1,hc'.2,hc⟩

/-- Differences above a point away from one. -/
theorem K_above {c : ℝ} (hc : 0 < c) (hc' : c < 1) : ∃ L > (0:ℝ), ∀ z x, 0 ≤ z → z ≤ c → z ≤ x → x ≤ 1 →
    K x-K z ≤ L*(x-z) := by
  let b := (1+c)/2
  have hb : b < 1 := by simp only [b]; linarith
  have hb₀ : 0 < b := by simp only [b]; linarith
  refine ⟨slopeK b+2/(1-c),add_pos_of_nonneg_of_pos (slopeK_nn _) (by have := sub_pos.mpr hc'; positivity),
    fun z x hz hzc hzx hx => ?_⟩
  have hc₁ := sub_pos.mpr hc'
  rcases le_or_gt x b with h|h
  · refine (kernel_upper hz hzx (h.trans_lt hb)).trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hzx))
    have := slopeK_mono (hz.trans hzx) h hb
    have : 0 < 2/(1-c) := by positivity
    linarith
  · have h₁ : K x ≤ 1 := by have := K_monotone hx; rwa [K_one] at this
    have h₂ : 0 ≤ K z := by have := K_monotone hz; rwa [K_zero] at this
    have h₃ : 1 ≤ 2/(1-c)*(x-z) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc₁]; simp only [b] at h; linarith
    have h₄ := mul_nonneg (slopeK_nn b) (sub_nonneg.mpr hzx)
    linarith

theorem triple_agreement {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ),
    ∀ {ι : Type} [Fintype ι] (P : ι → ι → ℝ) (ε : ℝ), 0 < ε → ε ≤ ε₀ → Region P (fun _ => M-ε) →
      ∀ i j l, α ≤ |K (P j l)| → |K (P j l)| ≤ β → |K (P j l)| ≤ |K (P i l)| → |K (P i l)| ≤ |K (P i j)| →
        (|K (P i j)|-|K (P j l)|)*(|K (P i l)|-|K (P j l)|)^2 ≤ C*ε := by
  obtain ⟨C,hC,ε₀,h₀,h⟩ := triple_region hα
  obtain ⟨c,hc,hc',hcβ⟩ := K_top hβ
  obtain ⟨L,hL,hL'⟩ := K_above hc hc'
  refine ⟨L^3*C,by positivity,ε₀,h₀,fun {ι} _ P ε hε hε₀ hP i j l h₁ h₂ h₃ h₄ => ?_⟩
  have hu := hP.unit
  have hb (p q : ι) : |(|P p q|)| ≤ 1 := by rw [abs_abs]; exact hu.bound p q
  simp only [K_abs] at h₁ h₂ h₃ h₄ ⊢
  have k₁ := K_order (hb _ _) (hb _ _) h₃
  have k₂ := K_order (hb _ _) (hb _ _) h₄
  have k₃ : |P j l| ≤ c := K_order (hb _ _) (by rw [abs_of_pos hc]; exact hc'.le) (h₂.trans hcβ.le)
  have k₄ := h P ε hε hε₀ hP i j l (h₁.trans (K_self (abs_nonneg _) (hu.bound _ _))) k₁ k₂
  have k₅ := hL' _ _ (abs_nonneg (P j l)) k₃ (k₁.trans k₂) (hu.bound _ _)
  have k₆ := hL' _ _ (abs_nonneg (P j l)) k₃ k₁ (hu.bound _ _)
  have k₇ := pow_le_pow_left₀ (sub_nonneg.mpr h₃) k₆ 2
  calc _ ≤ L*(|P i j|-|P j l|)*(L*(|P i l|-|P j l|))^2 :=
        mul_le_mul k₅ k₇ (sq_nonneg _) (mul_nonneg hL.le (sub_nonneg.mpr (k₁.trans k₂)))
    _ = L^3*((|P i j|-|P j l|)*(|P i l|-|P j l|)^2) := by ring
    _ ≤ L^3*(C*ε) := mul_le_mul_of_nonneg_left k₄ (by positivity)
    _ = _ := by ring

/-- **Three fits, necessity.** The three labels may be named in any order, so the inequality holds
for the sorted absolute sign correlations. -/
theorem three_fits_bound {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ),
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n d : ℕ → ℕ, Upper n d →
      Typically n d (fun k X => ∀ V : Fin 3 → Space (d k), (∀ i, ‖V i‖ = 1) → (∀ i, M-ε ≤ score X (V i)) →
        ∀ i j l, |K ⟪V j,V l⟫| ∈ Set.Icc α β → |K ⟪V j,V l⟫| ≤ |K ⟪V i,V l⟫| →
          |K ⟪V i,V l⟫| ≤ |K ⟪V i,V j⟫| →
            (|K ⟪V i,V j⟫|-|K ⟪V j,V l⟫|)*(|K ⟪V i,V l⟫|-|K ⟪V j,V l⟫|)^2 ≤ C*ε) := by
  obtain ⟨C,hC,ε₀,h₀,h⟩ := triple_agreement (α := α/2) (β := (1+β)/2) (by positivity) (by linarith)
  refine ⟨16*C+1,by positivity,min (ε₀/2) 1,by positivity,fun ε hε hε₀ n d a => ?_⟩
  have hε₁ : 2*ε ≤ ε₀ := by have := hε₀.trans (min_le_left _ _); linarith
  have hε₂ : ε ≤ 1 := hε₀.trans (min_le_right _ _)
  let θ := min (ε/8) (min (α/2) ((1-β)/2))
  have hθ : 0 < θ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hθ₁ : θ ≤ ε/8 := min_le_left _ _
  have hθ₂ : θ ≤ α/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hθ₃ : θ ≤ (1-β)/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ,hρ,hK⟩ := K_uniform hθ
  refine (a 2 (min (ρ/2) ε) (by positivity)).mono fun k X hX V hV hs i j l hz hy hx => ?_
  obtain ⟨Q,w,hR,hg,hw⟩ := hX V hV
  have hu := hR.unit
  have hR' : Region Q (fun _ => M-2*ε) := hR.down fun p => by
    have h₁ : score X (V p)-w p ≤ min (ρ/2) ε := hw p
    have h₂ := hs p
    have h₃ : min (ρ/2) ε ≤ ε := min_le_right _ _
    linarith
  have hK' (p q : Fin 3) : |(|K ⟪V p,V q⟫|-|K (Q p q)|)| ≤ θ := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans (hK _ _ ?_ (hu.bound p q) ?_).le
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hV,hV,one_mul]
    · have h₁ : |⟪V p,V q⟫-Q p q| ≤ min (ρ/2) ε := by rw [abs_sub_comm]; exact hg p q
      have h₂ : min (ρ/2) ε ≤ ρ/2 := min_le_left _ _
      linarith
  have k₁ := abs_le.mp (hK' i j)
  have k₂ := abs_le.mp (hK' i l)
  have k₃ := abs_le.mp (hK' j l)
  have hsym := hu.sym
  let x := |K ⟪V i,V j⟫|
  let y := |K ⟪V i,V l⟫|
  let z := |K ⟪V j,V l⟫|
  let x' := |K (Q i j)|
  let y' := |K (Q i l)|
  let z' := |K (Q j l)|
  change -θ ≤ x-x' ∧ x-x' ≤ θ at k₁
  change -θ ≤ y-y' ∧ y-y' ≤ θ at k₂
  change -θ ≤ z-z' ∧ z-z' ≤ θ at k₃
  change (x-z)*(y-z)^2 ≤ _
  change z ≤ y at hy
  change y ≤ x at hx
  change α ≤ z ∧ z ≤ β at hz
  have hz₀ : 0 ≤ z := abs_nonneg _
  have hx₁ : x ≤ 1 := by
    simp only [x]; rw [K_abs]
    have h₁ : |⟪V i,V j⟫| ≤ 1 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hV,hV,one_mul]
    have := K_monotone h₁
    rwa [K_one] at this
  rcases le_or_gt ((y-z)^2) ε with ht|ht
  · have h₁ : (x-z)*(y-z)^2 ≤ 1*(y-z)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have : 0 ≤ C*ε := by positivity
    linarith
  have ht₁ : ε ≤ y-z := by
    by_contra! hc
    have := mul_le_mul hc.le hc.le (sub_nonneg.mpr hy) hε.le
    nlinarith
  have m₁ : (x-z)/2 ≤ x'-z' := by linarith
  have m₂ : (y-z)/2 ≤ y'-z' := by linarith
  have hyz : 0 ≤ (y-z)/2 := by linarith
  have hxz : 0 ≤ (x-z)/2 := by linarith
  have hfin : (x-z)*(y-z)^2/8 ≤ C*(2*ε) := by
    rcases le_total y' x' with hyx|hyx
    · have h₁ := h Q (2*ε) (by positivity) hε₁ hR' i j l (by change _ ≤ z'; linarith)
        (by change z' ≤ _; linarith) (by change z' ≤ y'; linarith) hyx
      change (x'-z')*(y'-z')^2 ≤ _ at h₁
      refine le_trans ?_ h₁
      calc _ = (x-z)/2*((y-z)/2)^2 := by ring
        _ ≤ _ := mul_le_mul m₁ (pow_le_pow_left₀ hyz m₂ 2) (sq_nonneg _) (hxz.trans m₁)
    · have e : Q l j = Q j l := hsym l j
      have h₁ := h Q (2*ε) (by positivity) hε₁ hR' i l j (by rw [e]; change _ ≤ z'; linarith)
        (by rw [e]; change z' ≤ _; linarith) (by rw [e]; change z' ≤ x'; linarith) hyx
      rw [e] at h₁
      change (y'-z')*(x'-z')^2 ≤ _ at h₁
      refine le_trans ?_ h₁
      have m₃ : (y-z)/2 ≤ x'-z' := by linarith
      calc _ = (y-z)/2*((x-z)/2*((y-z)/2)) := by ring
        _ ≤ (y'-z')*((x'-z')*(x'-z')) := mul_le_mul m₂ (mul_le_mul m₁ m₃ hyz (hxz.trans m₁))
          (mul_nonneg hxz hyz) (hyz.trans m₂)
        _ = _ := by ring
  linarith

end Lloyd.Joint
#print axioms Lloyd.Joint.three_fits_bound
