import JointSegment
import JointThreeFitsLower
/-! The construction for three labels which attains the sharp order. -/
open Finset Real Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

/-- The three rows with one skew pair of angle `φ`. -/
def rows (φ : ℝ) : Fin 3 → Space 3 :=
  ![!₂[cos φ,sin φ,0],!₂[0,0,1],!₂[sin φ,cos φ,0]]

/-- Three labels with diagonal `v`. -/
def three (v p q r : ℝ) : Fin 3 → Fin 3 → ℝ := ![![v,p,q],![p,v,r],![q,r,v]]

theorem rows_gram (φ : ℝ) (i j : Fin 3) : ⟪rows φ i,rows φ j⟫ = three 1 0 (sin (2*φ)) 0 i j := by
  have h := sin_sq_add_cos_sq φ
  have h₁ := sin_two_mul φ
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [rows,three] <;> nlinarith

theorem rows_pair (φ ψ : ℝ) (i : Fin 3) : 1-(φ-ψ)^2/2 ≤ ⟪rows φ i,rows ψ i⟫ := by
  have h := one_sub_sq_div_two_le_cos (x := φ-ψ)
  have h₁ := cos_sub φ ψ
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  fin_cases i <;> simp [rows] <;> nlinarith [sq_nonneg (φ-ψ)]

theorem arcsin_half {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) : arcsin t-arcsin s ≤ 2*(t-s) := by
  have h := kernel_upper hs hst (by linarith)
  have h₁ : 1/2 ≤ √(1-t^2) := le_sqrt_of_sq_le (by nlinarith)
  have h₂ : slopeK t ≤ scaleK*2 := by
    rw [slopeK,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ scaleK_pos.le
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hst)
  have h₄ : scaleK*(arcsin t-arcsin s) ≤ scaleK*(2*(t-s)) := by
    have : K t-K s = scaleK*(arcsin t-arcsin s) := by simp only [K]; ring
    linarith
  exact le_of_mul_le_mul_left h₄ scaleK_pos

theorem slope_ratio {c v : ℝ} (hc : 0 ≤ c) (hcv : c ≤ v) (hv : v < 1) :
    1-2*(v-c)/(1-c) ≤ slopeK c/slopeK v := by
  have hv₁ : 0 < 1-v^2 := by nlinarith
  have hc₁ : 0 < 1-c^2 := by nlinarith
  have h₁ : slopeK c/slopeK v = √((1-v^2)/(1-c^2)) := by
    rw [sqrt_div hv₁.le,slopeK,slopeK]
    have := (sqrt_pos.mpr hv₁).ne'
    have := (sqrt_pos.mpr hc₁).ne'
    have := scaleK_pos.ne'
    field_simp
  have h₂ : (1-v^2)/(1-c^2) ≤ 1 := (div_le_one hc₁).mpr (by nlinarith)
  have h₃ : 0 ≤ (1-v^2)/(1-c^2) := by positivity
  have h₄ : (1-v^2)/(1-c^2) ≤ √((1-v^2)/(1-c^2)) := le_sqrt_of_sq_le (by nlinarith)
  rw [h₁]
  refine le_trans ?_ h₄
  have hc₂ : 0 < 1-c := by linarith
  rw [le_div_iff₀ hc₁]
  have e : (1-2*(v-c)/(1-c))*(1-c^2) = 1-c^2-2*(v-c)*(1+c) := by field_simp; ring
  rw [e]; nlinarith

/-- The interval in which one correlation catches up. -/
theorem catch_up {a c l θ : ℝ} (hc : 0 ≤ c) (hca : c < a) (hl : 0 < l) (hl₁ : l ≤ 2*(a-c)) (hal : a+l < 1)
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1/2) {η : ℝ} (hη : 0 < η) :
    ∃ g : Fin 3 → ℝ, Walk 3 (three a a c c) (three (a+l) a (c+l*θ) c) g ∧
      ∀ i, potential (a+l)-potential a-18*(θ*(a-c)/(1-c))^2*(D (a+l)*l)-η ≤ g i := by
  have ha : 0 ≤ a := hc.trans hca.le
  let σ := slopeK c/slopeK (a+l)
  have hs₀ : 0 < slopeK (a+l) := div_pos scaleK_pos (sqrt_pos.mpr (by nlinarith))
  have hσ₀ : 0 ≤ σ := div_nonneg (slopeK_nn _) hs₀.le
  have hσ₁ : σ ≤ 1 := (div_le_one hs₀).mpr (slopeK_mono hc (by linarith) hal)
  have hσ₂ : 1-σ ≤ 6*(a-c)/(1-c) := by
    have h₁ := slope_ratio hc (show c ≤ a+l by linarith) hal
    have h₂ : 2*(a+l-c)/(1-c) ≤ 6*(a-c)/(1-c) := div_le_div_of_nonneg_right (by linarith) (by linarith)
    simp only [σ]; linarith
  let κ := (θ*(1-σ))^2/2
  have hκ₀ : 0 ≤ κ := by positivity
  have hκ₁ : κ ≤ 1 := by
    have h₁ : θ*(1-σ) ≤ 1*1 := mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
    have h₂ : 0 ≤ θ*(1-σ) := mul_nonneg hθ (by linarith)
    simp only [κ]; nlinarith
  have hsin : sin (2*(arcsin θ/2)) = θ := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact sin_arcsin (by linarith) (by linarith)
  obtain ⟨g,hg,h⟩ := segment (P := three a a c c) (w := rows (arcsin θ/2)) (u := a) (v := a+l) (κ := κ)
    ha (by linarith) hal.le hκ₁ hκ₀ (fun x h hx hh hxh => by
      rw [add_sub_cancel_left] at hxh
      have hxθ : 0 ≤ x*θ := mul_nonneg hx hθ
      have hhθ : 0 ≤ h*θ := mul_nonneg hh.le hθ
      have hxθ' : x*θ ≤ x*(1/2) := mul_le_mul_of_nonneg_left hθ₁ hx
      have hhθ' : h*θ ≤ h*(1/2) := mul_le_mul_of_nonneg_left hθ₁ hh.le
      let A := K (a+x+h)-K (a+x)
      let B := K (c+(x+h)*θ)-K (c+x*θ)
      have hA := kernel_lower (x := a+x) (y := a+x+h) (by linarith) (by linarith) (by linarith)
      have hA' := kernel_upper (x := a+x) (y := a+x+h) (by linarith) (by linarith) (by linarith)
      have hB := kernel_lower (x := c+x*θ) (y := c+(x+h)*θ) (by linarith) (by linarith) (by linarith)
      have hB' := kernel_upper (x := c+x*θ) (y := c+(x+h)*θ) (by linarith) (by linarith) (by linarith)
      have e₁ : a+x+h-(a+x) = h := by ring
      have e₂ : c+(x+h)*θ-(c+x*θ) = h*θ := by ring
      rw [e₁] at hA hA'
      rw [e₂] at hB hB'
      change _ ≤ A at hA
      change A ≤ _ at hA'
      change _ ≤ B at hB
      change B ≤ _ at hB'
      have hs₁ : 0 < slopeK (a+x) := div_pos scaleK_pos (sqrt_pos.mpr (by nlinarith))
      have hA₀ : 0 < A := (mul_pos hs₁ hh).trans_le hA
      have hB₁ : B ≤ θ*A := by
        have h₁ := slopeK_mono (x := c+(x+h)*θ) (y := a+x) (by linarith) (by linarith) (by linarith)
        have h₂ := mul_le_mul_of_nonneg_right h₁ hhθ
        have h₃ := mul_le_mul_of_nonneg_left hA hθ
        linarith
      have hB₂ : θ*σ*A ≤ B := by
        have h₁ := slopeK_mono (x := c) (y := c+x*θ) hc (by linarith) (by linarith)
        have h₂ := slopeK_mono (x := a+x+h) (y := a+l) (by linarith) (by linarith) hal
        have h₃ := mul_le_mul_of_nonneg_right h₂ hh.le
        have h₄ : σ*A ≤ σ*(slopeK (a+l)*h) := mul_le_mul_of_nonneg_left (hA'.trans h₃) hσ₀
        have h₅ : σ*(slopeK (a+l)*h) = slopeK c*h := by simp only [σ]; field_simp
        have h₆ := mul_le_mul_of_nonneg_right h₁ hhθ
        have h₇ := mul_le_mul_of_nonneg_left h₄ hθ
        rw [h₅] at h₇
        linarith
      let θ' := B/A
      have ht₁ : θ' ≤ θ := (div_le_iff₀ hA₀).mpr hB₁
      have ht₂ : θ*σ ≤ θ' := (le_div_iff₀ hA₀).mpr hB₂
      have ht₀ : 0 ≤ θ' := (mul_nonneg hθ hσ₀).trans ht₂
      have hsin' : sin (2*(arcsin θ'/2)) = θ' := by
        rw [mul_div_cancel₀ _ two_ne_zero]; exact sin_arcsin (by linarith) (by linarith)
      refine ⟨rows (arcsin θ'/2),fun i j => ?_,fun i => ?_⟩
      · rw [rows_gram,rows_gram,hsin,hsin']
        change A*_ = _
        have h₁ : A*θ' = B := mul_div_cancel₀ _ hA₀.ne'
        have h₂ : K (a+(x+h))-K (a+x) = A := by simp only [A]; rw [add_assoc]
        fin_cases i <;> fin_cases j <;> simp [three,h₁,h₂,B]
      · refine le_trans ?_ (rows_pair _ _ i)
        have h₁ := arcsin_half ht₀ ht₁ hθ₁
        have h₂ := arcsin_le_arcsin ht₁
        have h₃ : (arcsin θ/2-arcsin θ'/2)^2 ≤ (θ*(1-σ))^2 := by
          refine pow_le_pow_left₀ (by linarith) ?_ 2
          linarith
        simp only [κ]; linarith) hη
  have e : (fun i j => three a a c c i j+(a+l-a)*⟪rows (arcsin θ/2) i,rows (arcsin θ/2) j⟫) =
      three (a+l) a (c+l*θ) c := by
    funext i j
    rw [rows_gram,hsin,add_sub_cancel_left]
    fin_cases i <;> fin_cases j <;> simp [three]
  rw [e] at hg
  refine ⟨g,hg,fun i => le_trans ?_ (h i)⟩
  have h₁ := upper_area ha (show a ≤ a+l by linarith) hal
  rw [add_sub_cancel_left] at h₁
  have h₂ : κ ≤ 18*(θ*(a-c)/(1-c))^2 := by
    have h₃ : θ*(1-σ) ≤ θ*(6*(a-c)/(1-c)) := mul_le_mul_of_nonneg_left hσ₂ hθ
    have h₄ := pow_le_pow_left₀ (mul_nonneg hθ (by linarith)) h₃ 2
    have e₁ : (θ*(6*(a-c)/(1-c)))^2 = 36*(θ*(a-c)/(1-c))^2 := by ring
    rw [e₁] at h₄
    simp only [κ]; linarith
  have h₅ : κ*(potential (a+l)-potential a) ≤ 18*(θ*(a-c)/(1-c))^2*(D (a+l)*l) :=
    mul_le_mul h₂ h₁ (sub_nonneg.mpr (potential_mono ha (by linarith) hal.le)) (by positivity)
  linarith

theorem rows_plain (i j : Fin 3) : ⟪rows 0 i,rows 0 j⟫ = three 1 0 0 0 i j := by
  rw [rows_gram,mul_zero,sin_zero]

/-- Three equal rows. -/
theorem common {c η : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hη : 0 < η) :
    ∃ g : Fin 3 → ℝ, Walk 3 0 (three c c c c) g ∧ ∀ i, potential c-η ≤ g i := by
  have e₁ : ⟪rows 0 1,rows 0 1⟫ = 1 := by rw [rows_plain]; simp [three]
  obtain ⟨g,hg,h⟩ := segment_plain (P := (0 : Fin 3 → Fin 3 → ℝ)) (w := fun _ => rows 0 1)
    le_rfl hc hc' (fun _ => e₁) (fun _ _ => Or.inr ⟨e₁,rfl⟩) hη
  have e : (fun i j : Fin 3 => (0 : Fin 3 → Fin 3 → ℝ) i j+(c-0)*⟪rows 0 1,rows 0 1⟫) = three c c c c := by
    funext i j
    rw [e₁]
    fin_cases i <;> fin_cases j <;> simp [three]
  rw [e] at hg
  exact ⟨g,hg,fun i => by simpa [potential_zero] using h i⟩

/-- One pair continues together. -/
theorem together {c a η : ℝ} (hc : 0 ≤ c) (hca : c < a) (ha : a ≤ 1) (hη : 0 < η) :
    ∃ g : Fin 3 → ℝ, Walk 3 (three c c c c) (three a a c c) g ∧ ∀ i, potential a-potential c-η ≤ g i := by
  let w : Fin 3 → Space 3 := ![rows 0 0,rows 0 0,rows 0 1]
  have hw (i j : Fin 3) : ⟪w i,w j⟫ = three 1 1 0 0 i j := by
    have h := rows_plain
    fin_cases i <;> fin_cases j <;>
      first | exact (h 0 0).trans (by simp [three]) | exact (h 0 1).trans (by simp [three])
            | exact (h 1 0).trans (by simp [three]) | exact (h 1 1).trans (by simp [three])
  obtain ⟨g,hg,h⟩ := segment_plain (P := three c c c c) (w := w) hc hca ha
    (fun i => by rw [hw]; fin_cases i <;> simp [three])
    (fun i j => by rw [hw]; fin_cases i <;> fin_cases j <;> simp [three]) hη
  have e : (fun i j => three c c c c i j+(a-c)*⟪w i,w j⟫) = three a a c c := by
    funext i j
    rw [hw]
    fin_cases i <;> fin_cases j <;> simp [three]
  rw [e] at hg
  exact ⟨g,hg,h⟩

/-- All rows continue in orthogonal directions. -/
theorem separate {v p q r η : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (hη : 0 < η) :
    ∃ g : Fin 3 → ℝ, Walk 3 (three v p q r) (three 1 p q r) g ∧ ∀ i, M-potential v-η ≤ g i := by
  obtain ⟨g,hg,h⟩ := segment_plain (P := three v p q r) (w := rows 0) hv hv' le_rfl
    (fun i => by rw [rows_plain]; fin_cases i <;> simp [three])
    (fun i j => by rw [rows_plain]; fin_cases i <;> fin_cases j <;> simp [three]) hη
  have e : (fun i j => three v p q r i j+(1-v)*⟪rows 0 i,rows 0 j⟫) = three 1 p q r := by
    funext i j
    rw [rows_plain]
    fin_cases i <;> fin_cases j <;> simp [three]
  rw [e] at hg
  exact ⟨g,hg,h⟩

theorem Walk.region {P : Fin 3 → Fin 3 → ℝ} {z : Fin 3 → ℝ} (hu : ∀ i, P i i = 1)
    (h : ∀ η > 0, ∃ g : Fin 3 → ℝ, Walk 3 0 P g ∧ ∀ i, z i-4*η ≤ g i) : Region P z := by
  intro η hη
  obtain ⟨g,hg,h₁⟩ := h (η/4) (by positivity)
  obtain ⟨N,R,S,hb,hG,hs⟩ := hg.blocks hu
  refine ⟨3,N,R,S,hb,fun i j => by rw [hG,sub_self,abs_zero]; exact hη.le,fun i => ?_⟩
  rw [hs]; linarith [h₁ i]

/-- The explicit construction in Gram coordinates. -/
theorem triangle_region {a b c l : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hca : c < a) (hl : 0 < l)
    (hl₁ : l ≤ 2*(a-c)) (hal : a+l < 1) (hbl : b-c ≤ l/2) :
    Region (three 1 a b c) (fun _ => M-18*((b-c)/l*(a-c)/(1-c))^2*(D (a+l)*l)) := by
  refine Walk.region (fun i => by fin_cases i <;> simp [three]) fun η hη => ?_
  obtain ⟨g₁,h₁,k₁⟩ := common hc (by linarith) hη
  obtain ⟨g₂,h₂,k₂⟩ := together hc.le hca (by linarith) hη
  obtain ⟨g₃,h₃,k₃⟩ := catch_up (θ := (b-c)/l) hc.le hca hl hl₁ hal (div_nonneg (by linarith) hl.le)
    (by rw [div_le_iff₀ hl]; linarith) hη
  obtain ⟨g₄,h₄,k₄⟩ := separate (v := a+l) (p := a) (q := b) (r := c) (by linarith) hal hη
  rw [mul_div_cancel₀ _ hl.ne',add_sub_cancel] at h₃
  refine ⟨_,((h₁.trans h₂).trans h₃).trans h₄,fun i => ?_⟩
  simp only [Pi.add_apply]
  linarith [k₁ i,k₂ i,k₃ i,k₄ i]

theorem equal_region {c : ℝ} (hc : 0 < c) (hc' : c < 1) : Region (three 1 c c c) (fun _ => M) := by
  refine Walk.region (fun i => by fin_cases i <;> simp [three]) fun η hη => ?_
  obtain ⟨g₁,h₁,k₁⟩ := common hc hc'.le hη
  obtain ⟨g₄,h₄,k₄⟩ := separate (v := c) (p := c) (q := c) (r := c) hc.le hc' hη
  refine ⟨_,h₁.trans h₄,fun i => ?_⟩
  simp only [Pi.add_apply]
  linarith [k₁ i,k₄ i]

theorem K_lower {c a : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (ha : a ≤ 1) : scaleK*(a-c) ≤ K a-K c := by
  rcases hca.eq_or_lt with rfl|h
  · simp
  have h₁ := K_strong (x := a) (y := c) (by rw [abs_of_nonneg (hc.trans hca)]; exact ha)
    (by rw [abs_of_nonneg hc]; linarith)
  refine le_of_mul_le_mul_right ?_ (sub_pos.mpr h)
  linarith

/-- **Three fits, attainability.** Prescribed positive correlations with a small lower gap occur with
deficit of the sharp order. -/
theorem triple_attained {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : ∃ C > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ x y z : ℝ, α ≤ z → z ≤ y → y ≤ x → x ≤ β → y-z ≤ δ → ∃ P : Fin 3 → Fin 3 → ℝ,
      K (P 0 1) = x ∧ K (P 0 2) = y ∧ K (P 1 2) = z ∧ Region P (fun _ => M-C*((x-z)*(y-z)^2)) := by
  obtain ⟨t,ht,ht',htβ⟩ := K_top hβ
  have hs := scaleK_pos
  let e := 1-t
  have he : 0 < e := sub_pos.mpr ht'
  have hD : 0 < D ((1+t)/2) :=
    sqrt_pos.mpr (div_pos scaleK_pos (sqrt_pos.mpr (by nlinarith)))
  refine ⟨36*D ((1+t)/2)/(e*scaleK)^3,by positivity,scaleK*e/4,by positivity,
    fun x y z hz hzy hyx hx hyz => ?_⟩
  have hinv (x : ℝ) (h₀ : 0 < x) (h₁ : x ≤ β) : ∃ a, 0 < a ∧ a ≤ t ∧ K a = x := by
    obtain ⟨a,ha,h⟩ := intermediate_value_Icc ht.le K_cont.continuousOn
      (show x ∈ Set.Icc (K 0) (K t) from ⟨by rw [K_zero]; exact h₀.le,h₁.trans htβ.le⟩)
    refine ⟨a,lt_of_le_of_ne ha.1 fun h' => ?_,ha.2,h⟩
    rw [←h',K_zero] at h; linarith
  obtain ⟨a,ha,hat,rfl⟩ := hinv x (by linarith) hx
  obtain ⟨b,hb,hbt,rfl⟩ := hinv y (by linarith) (by linarith)
  obtain ⟨c,hc,hct,rfl⟩ := hinv z (by linarith) (by linarith)
  have hba := K_order (by rw [abs_of_pos hb]; linarith) (by rw [abs_of_pos ha]; linarith) hyx
  have hcb := K_order (by rw [abs_of_pos hc]; linarith) (by rw [abs_of_pos hb]; linarith) hzy
  refine ⟨three 1 a b c,by simp [three],by simp [three],by simp [three],?_⟩
  rcases (hcb.trans hba).eq_or_lt with h|hca
  · subst h
    have : b = c := le_antisymm hba hcb
    subst this
    refine (equal_region hc (by linarith)).down fun i => ?_
    simp
  let l := min (2*(a-c)) ((1-a)/2)
  have hl : 0 < l := lt_min (by linarith) (by linarith)
  have hl₁ : l ≤ 2*(a-c) := min_le_left _ _
  have hl₂ : l ≤ (1-a)/2 := min_le_right _ _
  have k₁ := K_lower hc.le hca.le (by linarith)
  have k₂ := K_lower hc.le hcb (by linarith)
  have hbc : b-c ≤ e/4 := by
    refine le_of_mul_le_mul_left ?_ hs
    linarith
  have hbl : b-c ≤ l/2 := by
    have : 2*(b-c) ≤ l := le_min (by linarith) (by simp only [e] at hbc; linarith)
    linarith
  have hle : (a-c)*e ≤ 2*l := by
    have h₁ : (a-c)*e ≤ (a-c)*1 := mul_le_mul_of_nonneg_left (by simp only [e]; linarith) (by linarith)
    have h₂ : (a-c)*e ≤ 1*e := mul_le_mul_of_nonneg_right (by linarith) he.le
    have h₃ : (a-c)*e ≤ 1-a := by
      have : (a-c)*(1-t) ≤ 1*(1-a) := mul_le_mul (by linarith) (by linarith) he.le zero_le_one
      simpa only [one_mul] using this
    have : (a-c)*e/2 ≤ l := le_min (by linarith) (by linarith)
    linarith
  refine (triangle_region hc hcb hca hl hl₁ (by linarith) hbl).down fun i => ?_
  have hDl : D (a+l) ≤ D ((1+t)/2) := D_mono (by linarith) (by linarith) (by linarith)
  have hce : e ≤ 1-c := by simp only [e]; linarith
  have h₁ : 18*((b-c)/l*(a-c)/(1-c))^2*(D (a+l)*l) ≤ 36*D ((1+t)/2)/e^3*((a-c)*(b-c)^2) := by
    have h₂ : ((b-c)/l*(a-c)/(1-c))^2 ≤ ((b-c)/l*(a-c)/e)^2 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg (div_nonneg (by linarith) hl.le) (by linarith)) (by linarith))
        (div_le_div_of_nonneg_left (mul_nonneg (div_nonneg (by linarith) hl.le) (by linarith)) he hce) 2
    have h₃ : 18*((b-c)/l*(a-c)/(1-c))^2*(D (a+l)*l) ≤ 18*((b-c)/l*(a-c)/e)^2*(D ((1+t)/2)*l) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (mul_le_mul_of_nonneg_right hDl hl.le)
        (mul_nonneg (D_nonneg _) hl.le) (by positivity)
    have h₄ : 18*((b-c)/l*(a-c)/e)^2*(D ((1+t)/2)*l) =
        18*D ((1+t)/2)/e^3*((a-c)*(b-c)^2)*((a-c)*e/l) := by field_simp
    have h₅ : (a-c)*e/l ≤ 2 := (div_le_iff₀ hl).mpr hle
    have h₆ : 0 ≤ 18*D ((1+t)/2)/e^3*((a-c)*(b-c)^2) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg _))
    have h₇ := mul_le_mul_of_nonneg_left h₅ h₆
    have h₈ : 18*D ((1+t)/2)/e^3*((a-c)*(b-c)^2)*2 = 36*D ((1+t)/2)/e^3*((a-c)*(b-c)^2) := by ring
    linarith
  have h₂ : (scaleK*(a-c))*(scaleK*(b-c))^2 ≤ (K a-K c)*(K b-K c)^2 :=
    mul_le_mul k₁ (pow_le_pow_left₀ (mul_nonneg hs.le (by linarith)) k₂ 2) (sq_nonneg _) (by linarith)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 36*D ((1+t)/2)/(e*scaleK)^3 by positivity)
  have h₄ : 36*D ((1+t)/2)/(e*scaleK)^3*((scaleK*(a-c))*(scaleK*(b-c))^2) =
      36*D ((1+t)/2)/e^3*((a-c)*(b-c)^2) := by field_simp
  rw [h₄] at h₃
  change M-_ ≤ M-_
  linarith

end Lloyd.Joint
#print axioms Lloyd.Joint.triple_attained
