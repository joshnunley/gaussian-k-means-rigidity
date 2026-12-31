import GaussianQuantization

/-!
# The numbered population statements

Theorems 1 to 3 and Lemmas 4 to 9 of the paper, each in one statement. The names follow the
labels in the source of the paper.
-/

open Set Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace

noncomputable section
namespace Lloyd.Gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 6.** Midpoint integration for functions bounded by a multiple of the Gaussian kernel. -/
theorem midpoint_integration {f g h : E → ℝ} (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x) (ph : ∀ x, 0 < h x)
    (bf : ∃ c, ∀ x, f x ≤ c*kernel x) (bg : ∃ c, ∀ x, g x ≤ c*kernel x) (bh : ∃ c, ∀ x, h x ≤ c*kernel x)
    (he : ∀ x y, f x*g y ≤ h ((1/2:ℝ) • (x+y))^2) : (∫ x, f x)*(∫ y, g y) ≤ (∫ z, h z)^2 := by
  obtain ⟨a,ha⟩ := bf
  obtain ⟨b,hb⟩ := bg
  obtain ⟨c,hc⟩ := bh
  let C := max 1 (max a (max b c))
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h₁ : a ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : b ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₃ : c ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hk (u : E → ℝ) {q : ℝ} (hq : q ≤ C) (hu : ∀ x, u x ≤ q*kernel x) (x : E) : C⁻¹*u x ≤ kernel x := by
    rw [inv_mul_le_iff₀ hC]
    exact (hu x).trans (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le)
  have key := comparison (f := fun x => C⁻¹*f x) (g := fun x => C⁻¹*g x) (h := fun x => C⁻¹*h x)
    (continuous_const.mul cf) (continuous_const.mul cg) (continuous_const.mul ch)
    (fun x => mul_pos (inv_pos.mpr hC) (pf x)) (fun x => mul_pos (inv_pos.mpr hC) (pg x))
    (fun x => mul_pos (inv_pos.mpr hC) (ph x)) (hk f h₁ ha) (hk g h₂ hb) (hk h h₃ hc) fun x y => by
      have h₄ := mul_le_mul_of_nonneg_left (he x y) (sq_nonneg C⁻¹)
      calc _ = C⁻¹^2*(f x*g y) := by ring
        _ ≤ _ := h₄
        _ = _ := by rw [half]; ring
  simp only [integral_const_mul] at key
  have h₅ : C⁻¹^2*((∫ x, f x)*(∫ y, g y)) ≤ C⁻¹^2*(∫ z, h z)^2 := by
    calc _ = C⁻¹*(∫ x, f x)*(C⁻¹*∫ y, g y) := by ring
      _ ≤ _ := key
      _ = _ := by ring
  exact le_of_mul_le_mul_left h₅ (by positivity)

/-- **Lemma 6, real line.** Here integrability suffices. -/
theorem midpoint_integration_line {f g h : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (ch : Continuous h) (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x) (ph : ∀ x, 0 < h x)
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (he : ∀ x y, f x*g y ≤ h ((x+y)/2)^2) : (∫ x, f x)*(∫ y, g y) ≤ (∫ z, h z)^2 :=
  line_comparison ⟨cf,pf,hf⟩ ⟨cg,pg,hg⟩ ⟨ch,ph,hh⟩ he

/-- A continuous function with the midpoint inequality is concave. -/
theorem concave_midpoint {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {f : V → ℝ} (hc : Continuous f)
    (hm : ∀ x y, f x+f y ≤ 2*f ((1/2:ℝ) • (x+y))) : ConcaveOn ℝ univ f := by
  refine ⟨convex_univ,fun x _ y _ a b ha hb hab => ?_⟩
  have h := log_chord (f := fun t : ℝ => f ((1-t) • x+t • y)) (by fun_prop) (fun s t => by
    refine (hm _ _).trans (le_of_eq ?_)
    congr 2
    module)
  have h₁ := h.2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp) (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp) ha hb hab
  have e : 1-b = a := by linarith
  simpa [e] using h₁

end Lloyd.Gauss

namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 7.** Strictness for sections. -/
theorem section_strictness {A B C : Set E} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C) (pa : 0 < probG A) (pb : 0 < probG B)
    (h : ∀ x ∈ A, ∀ y ∈ B, (1/2:ℝ) • (x+y) ∈ C) :
    (∀ r : ℝ, 0 ≤ r → (∀ x ∈ A, ∀ y ∈ B, r ≤ ‖x-y‖) →
      probG A*probG B ≤ Real.exp (-(r^2/4))*probG C^2) ∧
    (probG A*probG B = probG C^2 → A = B ∧ B = C) := by
  have hn := normalizer_pos E
  have ha : 0 < amount A := by have := mul_pos pa hn; rwa [probG,div_mul_cancel₀ _ hn.ne'] at this
  have hb : 0 < amount B := by have := mul_pos pb hn; rwa [probG,div_mul_cancel₀ _ hn.ne'] at this
  refine ⟨fun r hr hs => ?_,fun he => ?_⟩
  · have h₁ := separated hA hB hC h hr fun x hx y hy => by rw [dist_eq_norm]; exact hs x hx y hy
    have h₂ : Real.exp (-(r^2/8))^2 = Real.exp (-(r^2/4)) := by
      rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow,h₂] at h₁
    rw [probG,probG,probG,div_mul_div_comm,div_pow,←mul_div_assoc,←sq (normalizer E)]
    exact div_le_div_of_nonneg_right h₁ (sq_nonneg _)
  · have h₁ : amount A*amount B = amount C^2 := by
      rw [probG,probG,probG,div_mul_div_comm,div_pow,←sq (normalizer E)] at he
      exact (div_left_inj' (pow_ne_zero 2 hn.ne')).mp he
    obtain ⟨h₂,h₃⟩ := strict_equality hA hB hC ca cb cc ha hb h h₁
    exact ⟨h₂,h₂.symm.trans h₃.symm⟩

variable [Fintype ι] [DecidableEq ι] {A : ι → E} {i j : ι}

/-- **Lemma 4.** The derivative of the cell probabilities under offsets is the weighted Laplacian of
the faces. For offsets from a linear function it is the first moment of the cell. The face matrix
of a centroidal tuple annihilates the sites. -/
theorem offset_lemma (ha : Function.Injective A) :
    (∀ (z : ι → ℝ) (i : ι), HasDerivAt (fun t : ℝ => offsetMass A (t • z) i) (laplace A z i) 0) ∧
    (∀ (u : E) (i : ι), laplace A (fun k => ⟪u,A k⟫) i = cellLinear A i u) ∧
    (Centroidal A → ∀ i, ∑ j, faceMatrix A i j • A j = 0) :=
  ⟨offset_derivative ha,fun u i => cell_flux ha i u,fun hc i => face_centers ha hc i⟩

/-- **Lemma 5.** A direction of negative face energy improves the objective in both directions. -/
theorem gain_lemma [Nonempty ι] (ha : Function.Injective A) {u : E} (hu : ‖u‖ = 1) (hp : ∀ i, ⟪A i,u⟫ = 0)
    {h : ι → ℝ} (hb : ∑ i, ∑ j, h i*faceMatrix A i j*h j < 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, 1 ≤ m ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), gain A+c*t^2 < gain (fun i => A i+((m*t)*h i) • u) := by
  have h₁ : -2*meanBid A (penalty h) < energy A h := by
    have e₁ (i : ι) : ∑ j, h i*faceMatrix A i j*h j = h i*(cellMass A i*h i-laplace A h i) := by
      rw [←face_action A i h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e₁] at hb
    have e₂ : ∑ i, h i*(cellMass A i*h i-laplace A h i) = -2*meanBid A (penalty h)-energy A h := by
      rw [meanBid,energy,Finset.mul_sum,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [penalty]; ring
    linarith
  obtain ⟨m,c,hc,h₂⟩ := gain_improvement ha ⟨hu,hp⟩ h₁
  refine ⟨c,hc,m,?_,h₂⟩
  by_contra! hm
  obtain ⟨t,ht,ht₀⟩ := (h₂.and self_mem_nhdsWithin).exists
  have e : pushSites A u h (m*t) = A := by
    funext i; rw [pushSites,Nat.lt_one_iff.mp hm]; simp
  rw [e] at ht
  have : 0 < c*t^2 := mul_pos hc (by have : t ≠ 0 := ht₀; positivity)
  linarith

/-- **Lemma 8.** The smoothed transverse masses, densities and cell masses are positive, continuous and
log concave. The densities have partial derivatives, and the derivative of the smoothed cell mass is an
integral of one of them. For a centroidal tuple the face weight and the corrected moments converge in
both orientations of the pair. -/
theorem smoothing_lemma (ha : Function.Injective A) (hij : i ≠ j) :
    (∀ m : ℕ,
      ((∀ v w, 0 < softT A i j m v w) ∧ Continuous (fun p : ℝ × ℝ => softT A i j m p.1 p.2) ∧
        ConcaveOn ℝ univ (fun p : ℝ × ℝ => Real.log (softT A i j m p.1 p.2))) ∧
      ((∀ v w, 0 < smoothTie A i j m v w) ∧ Continuous (fun p : ℝ × ℝ => smoothTie A i j m p.1 p.2) ∧
        ConcaveOn ℝ univ (fun p : ℝ × ℝ => Real.log (smoothTie A i j m p.1 p.2))) ∧
      ((∀ v, 0 < weightN A i j m v) ∧ Continuous (weightN A i j m) ∧
        ConcaveOn ℝ univ (fun v => Real.log (weightN A i j m v))) ∧
      (∀ v w, HasDerivAt (fun t => smoothTie A i j m t w) (partialV A i j m v w) v ∧
        HasDerivAt (fun t => smoothTie A i j m v t) (partialW A i j m v w) w) ∧
      HasDerivAt (weightN A i j m) (∫ s in Ioi (0:ℝ), partialV A i j m 0 s) 0) ∧
    (Centroidal A →
      Tendsto (fun m => smoothTie A i j m 0 0) atTop (𝓝 (tie A i j 0 0)) ∧
      Tendsto (fun m => 2/‖A i-A j‖^2*(∫ s in Ioi (0:ℝ), s*smoothTie A i j m 0 s)-
        deriv (weightN A i j m) 0) atTop (𝓝 (diagonal A i)) ∧
      Tendsto (fun m => 2/‖A i-A j‖^2*(∫ s in Ioi (0:ℝ), s*smoothTie A j i m 0 s)-
        deriv (weightN A j i m) 0) atTop (𝓝 (diagonal A j))) := by
  have h := ha.ne hij
  have hlog {f : ℝ → ℝ → ℝ} (hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hp : ∀ v w, 0 < f v w)
      (hm : ∀ v w r t, f v w*f r t ≤ f ((v+r)/2) ((w+t)/2)^2) :
      ConcaveOn ℝ univ (fun p : ℝ × ℝ => Real.log (f p.1 p.2)) := by
    refine concave_midpoint (hc.log fun p => (hp p.1 p.2).ne') fun p q => ?_
    have h₁ := log_mid (hp p.1 p.2) (hp q.1 q.2) (hm p.1 p.2 q.1 q.2)
    refine h₁.trans (le_of_eq ?_)
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
    congr 3 <;> ring
  refine ⟨fun m => ⟨⟨fun v w => softT_pos ..,softT_cont A i j m continuous_fst continuous_snd,
      hlog (softT_cont A i j m continuous_fst continuous_snd) (fun v w => softT_pos ..)
        fun v w r t => softT_mid ..⟩,
    ⟨fun v w => smooth_pos h m v w,smooth_cont A i j m continuous_fst continuous_snd,
      hlog (smooth_cont A i j m continuous_fst continuous_snd) (fun v w => smooth_pos h m v w)
        fun v w r t => smooth_mid h m v w r t⟩,
    ⟨weightN_pos h m,weightN_cont h m,?_⟩,
    fun v w => ⟨smooth_v h m v w,smooth_w h m v w⟩,weightN_deriv h m⟩,fun hc => ⟨?_,?_,?_⟩⟩
  · refine concave_midpoint ((weightN_cont h m).log fun v => (weightN_pos h m v).ne') fun v w => ?_
    refine (log_mid (weightN_pos h m v) (weightN_pos h m w) (weightN_mid h m v w)).trans (le_of_eq ?_)
    rw [smul_eq_mul]; congr 3; ring
  · exact smooth_limit h (regular_zero ha hij) tendsto_id tendsto_const_nhds tendsto_const_nhds
  · refine (axis_limit ha hij hc).congr fun m => ?_
    rw [(weightN_deriv h m).deriv]; rfl
  · refine (reverse_limit ha hij hc).congr fun m => ?_
    rw [(weightN_deriv h.symm m).deriv]; rfl

/-- **Lemma 9.** The deficit of the smoothed face along matched tails. The matching is given by `x` and
`y`, and `Ψ z = z-1-log z`. -/
theorem deficit_lemma (h : A i ≠ A j) (m : ℕ) {Ei Ej : ℝ}
    (hEi : Ei = 2/‖A i-A j‖^2*(∫ s in Ioi (0:ℝ), s*smoothTie A i j m 0 s)-deriv (weightN A i j m) 0)
    (hEj : Ej = 2/‖A i-A j‖^2*(∫ s in Ioi (0:ℝ), s*smoothTie A i j m s 0)-deriv (weightN A j i m) 0)
    (hi : 0 < Ei) (hj : 0 < Ej) {x y : ℝ → ℝ}
    (hx : ∀ u, 0 < u → 0 < x u ∧ ∫ z in Ioi (x u), smoothTie A i j m 0 z/z = u)
    (hy : ∀ u, 0 < u → 0 < y u ∧ ∫ z in Ioi (y u), smoothTie A i j m z 0/z = u)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Ej*(∫ u in a..b, x u/y u*((x u-y u)^2/(2*‖A i-A j‖^2)+
        (2*Real.log (softT A i j m (y u/2) (x u/2))-Real.log (softT A i j m 0 (x u))-
          Real.log (softT A i j m (y u) 0))+
        psi (smoothTie A i j m 0 (x u)/smoothTie A i j m (y u) 0))) ≤
      smoothTie A i j m 0 0^2-Ei*Ej := by
  have hflip (v w : ℝ) := smooth_flip h m v w
  have hEi' : (smoothAxis h m).E ‖A i-A j‖ = Ei := by
    rw [hEi,(weightN_deriv h m).deriv]; rfl
  have hEj' : (smoothAxis h.symm m).E ‖A i-A j‖ = Ej := by
    simp only [←hflip] at hEj
    rw [hEj,(weightN_deriv h.symm m).deriv]; rfl
  have hx' (u : ℝ) (hu : 0 < u) : x u = (smoothAxis h m).D.inverse u := by
    have h₁ := (smoothAxis h m).D.inv_spec hu
    exact (smoothAxis h m).D.tail_anti.injOn (hx u hu).1 h₁.1 ((hx u hu).2.trans h₁.2.symm)
  have hy' (u : ℝ) (hu : 0 < u) : y u = (smoothAxis h.symm m).D.inverse u := by
    have h₁ := (smoothAxis h.symm m).D.inv_spec hu
    refine (smoothAxis h.symm m).D.tail_anti.injOn (hy u hu).1 h₁.1 (Eq.trans ?_ h₁.2.symm)
    refine Eq.trans ?_ (hy u hu).2
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change smoothTie A j i m 0 z/z = _
    rw [hflip]
  have h₁ := (smoothSection h m).deficit (reverseSection h m) (length_pos h) ha hab.le
    (by rw [hEi']; exact hi) (by rw [hEj']; exact hj) (hflip 0 0)
  rw [hEi',hEj'] at h₁
  refine le_trans (le_of_eq ?_) h₁
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hab.le] at hu
  have hu₀ : 0 < u := ha.trans_le hu.1
  simp only [hx' u hu₀,hy' u hu₀]
  rw [←hflip _ 0]
  change _ = (smoothAxis h m).D.inverse u/(smoothAxis h.symm m).D.inverse u*
    (((smoothAxis h m).D.inverse u-(smoothAxis h.symm m).D.inverse u)^2/(2*‖A i-A j‖^2)+
      (2*softPath A i j m _ _ (1/2)-softPath A i j m _ _ 0-softPath A i j m _ _ 1)+psi _)
  simp only [softPath,zero_mul,sub_zero,one_mul,sub_self]
  rw [show (1/2:ℝ)*(smoothAxis h.symm m).D.inverse u = (smoothAxis h.symm m).D.inverse u/2 by ring,
    show (1-1/2:ℝ)*(smoothAxis h m).D.inverse u = (smoothAxis h m).D.inverse u/2 by ring]
  rfl

variable [Nontrivial ι]

/-- **Theorem 1.** Pairwise optimality. -/
theorem pairwise_optimality (hd : Fintype.card ι-1 ≤ finrank ℝ E) :
    (∀ A : ι → E, List.TFAE [PairLocal A,IsLocalMin distortion A,∀ B : ι → E, distortion A ≤ distortion B,
      simplexGram A (bestScale ι),distortion A = (finrank ℝ E:ℝ)-explained ι]) ∧
    (∃ A : ι → E, PairLocal A) ∧
    ∀ A B : ι → E, PairLocal A → PairLocal B → ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i, T (A i) = B i := by
  refine ⟨fun A => ?_,?_,fun A B ha hb => ?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := classification hd A
    tfae_have 1 ↔ 3 := h₁
    tfae_have 3 ↔ 2 := h₂
    tfae_have 2 ↔ 4 := h₃
    tfae_have 4 ↔ 5 := h₄
    tfae_finish
  · obtain ⟨A,hA⟩ := min_exists ι E
    exact ⟨A,(classification hd A).1.mpr hA⟩
  · have h₁ {A : ι → E} (h : PairLocal A) := (classification hd A).2.1.mp ((classification hd A).1.mp h)
    exact optimal_orbit hd (h₁ ha) (h₁ hb)

/-- **Theorem 2.** Dimension and stability. The maximum of the explained variance in the next
dimension is attained, so the growth is stated for a maximizer there. -/
theorem dimension_stability :
    (∃ A : ι → E, ∀ B : ι → E, distortion A ≤ distortion B) ∧
    (∀ A : ι → E, (finrank ℝ E:ℝ)-explained ι ≤ distortion A ∧
      (distortion A = (finrank ℝ E:ℝ)-explained ι ↔ simplexGram A (bestScale ι))) ∧
    (∀ A : ι → E, PairLocal A →
      finrank ℝ (vectorSpan ℝ (range A)) = min (finrank ℝ E) (Fintype.card ι-1)) ∧
    (finrank ℝ E < Fintype.card ι-1 →
      (∀ A : ι → E, (finrank ℝ E:ℝ)-explained ι < distortion A) ∧
      ∃ B : ι → WithLp 2 (E × ℝ), ∀ A : ι → E,
        (finrank ℝ E:ℝ)-distortion A < (finrank ℝ (WithLp 2 (E × ℝ)):ℝ)-distortion B) := by
  refine ⟨min_exists ι E,sharp_bound,fun A => pair_dimension,fun hd => ⟨strict_below hd,?_⟩⟩
  obtain ⟨B,hB⟩ := min_exists ι (WithLp 2 (E × ℝ))
  refine ⟨B,fun A => ?_⟩
  obtain ⟨C,hC⟩ := strict_growth hd A
  linarith [hB C]

/-- **Theorem 3.** Face rigidity and escape. -/
theorem face_rigidity (ha : Function.Injective A) (hc : Centroidal A) :
    List.TFAE [TwoSite (faceMatrix A),AffineIndependent ℝ A,simplexGram A (bestScale ι)] ∧
    (TwoSite (faceMatrix A) → (∀ i, cellMass A i = 1/(Fintype.card ι:ℝ)) ∧
      ∀ i j, faceMatrix A i j = cellMass A i*cellMass A j) ∧
    (¬TwoSite (faceMatrix A) → ∀ u : E, ‖u‖ = 1 → (∀ i, ⟪A i,u⟫ = 0) →
      ∃ h : ι → ℝ, (∃ i j, ∀ k, i ≠ k → j ≠ k → h k = 0) ∧ ∃ c : ℝ, 0 < c ∧
        ∀ᶠ t in 𝓝[≠] (0:ℝ), distortion (fun i => A i+(t*h i) • u)+c*t^2 < distortion A) := by
  obtain ⟨h₁,h₂⟩ := centroidal_tests ha hc
  refine ⟨?_,fun h => ?_,fun h u hu hp => ?_⟩
  · tfae_have 1 ↔ 2 := h₁
    tfae_have 2 ↔ 3 := h₂
    tfae_finish
  · obtain ⟨h₃,h₄,_⟩ := gaussian_rigidity ha hc h
    exact ⟨h₄,h₃⟩
  · obtain ⟨i,j,v,c,h₃,h₄,h₅⟩ := two_site_escape ha hc ⟨hu,hp⟩ fun h₆ => h (h₁.mpr (h₂.mpr h₆))
    exact ⟨v,⟨i,j,h₄⟩,c,h₃,h₅⟩

end Lloyd.Geometry

#print axioms Lloyd.Gauss.midpoint_integration
#print axioms Lloyd.Gauss.midpoint_integration_line
#print axioms Lloyd.Geometry.section_strictness
#print axioms Lloyd.Geometry.offset_lemma
#print axioms Lloyd.Geometry.gain_lemma
#print axioms Lloyd.Geometry.smoothing_lemma
#print axioms Lloyd.Geometry.deficit_lemma
#print axioms Lloyd.Geometry.pairwise_optimality
#print axioms Lloyd.Geometry.dimension_stability
#print axioms Lloyd.Geometry.face_rigidity
