import Simplex
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# A transverse patch for an ordinary Voronoi diagram

This argument is intrinsic. We take a line in the transverse
hyperplane, through a point with exactly two winning labels. All
inequalities except the active one remain strict for small steps.
-/

open Filter Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def margin (a b x : E) := ⟪a-b,x⟫ - (‖a‖^2-‖b‖^2)/2

theorem chain (a b c x : E) :
    margin a c x = margin a b x + margin b c x := by
  simp only [margin,inner_sub_left]
  ring

theorem margin_line (a b x v : E) (t : ℝ) :
    margin a b (x + t • v) = margin a b x + t * ⟪a-b,v⟫ := by
  simp only [margin,inner_add_right,real_inner_smul_right]
  ring

variable (A : ι → E)
abbrev Rival (i j : ι) := {k : ι // i ≠ k ∧ j ≠ k}

def Facet (i j : ι) : Prop :=
  ∃ x : E, margin (A i) (A j) x = 0 ∧
    ∀ k : Rival i j, 0 < margin (A i) (A k.val) x

/-- The three positive facets rule out every collinear ordering. -/
theorem transverse {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (fij : Facet A i j) (fik : Facet A i k) (fjk : Facet A j k)
    (q : ℝ) : A i - A k ≠ q • (A i - A j) := by
  rintro h
  obtain ⟨x,hx,px⟩ := fij
  obtain ⟨y,hy,py⟩ := fik
  obtain ⟨z,hz,pz⟩ := fjk
  have h1 := px ⟨k,hik,hjk⟩
  have h2 := py ⟨j,hij,hjk.symm⟩
  have h3 := pz ⟨i,hij.symm,hik.symm⟩
  change 0 < margin (A i) (A k) x at h1
  change 0 < margin (A i) (A j) y at h2
  change 0 < margin (A j) (A i) z at h3
  have eq (u : E) : margin (A i) (A k) u =
      margin (A i) (A k) x + q * margin (A i) (A j) u := by
    have ht := congrArg (fun r => q * r) hx
    simp only [margin, h, real_inner_smul_left, mul_zero] at ht ⊢
    linarith
  have hq : q < 0 := by
    by_contra! hn
    linarith [eq y, mul_nonneg hn h2.le]
  have h4 : margin (A i) (A j) z < 0 := by
    simp only [margin,inner_sub_left] at h3 ⊢
    linarith
  linarith [chain (A i) (A j) (A k) z, eq z, mul_pos_of_neg_of_neg hq h4]

theorem direction {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hinj : Function.Injective A)
    (fij : Facet A i j) (fik : Facet A i k) (fjk : Facet A j k) :
    ∃ v : E, ⟪A i-A j,v⟫ = 0 ∧ 0 < ⟪A i-A k,v⟫ := by
  let q := ⟪A i-A j,A i-A k⟫ / ‖A i-A j‖^2
  let v := A i-A k - q • (A i-A j)
  have hv : v ≠ 0 :=
    sub_ne_zero.mpr (transverse A hij hik hjk fij fik fjk q)
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hinj.ne hij))
  have he : ⟪A i-A j,v⟫ = 0 := by
    unfold v q
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  refine ⟨v,he,?_⟩
  have h : 0 < ⟪v,v⟫ := real_inner_self_pos.mpr hv
  have ht : ⟪v,v⟫ = ⟪A i-A k,v⟫ := by
    show ⟪A i-A k - q • (A i-A j),v⟫ = _
    rw [inner_sub_left, real_inner_smul_left, he, mul_zero, sub_zero]
  rwa [ht] at h

/-- The slack at the opposite endpoint, after the translation of the
normal coordinate. The defining row at the midpoint is the mean. -/
def nextSlack (a b c x : E) (s : ℝ) :=
  margin a c (x - (2*s / ‖a-b‖^2) • (a-b)) + s

theorem next_formula (a b c x : E) (s : ℝ) :
    nextSlack a b c x s = margin a c x +
      (s - 2*s / ‖a-b‖^2 * ⟪a-c,a-b⟫) := by
  simp only [nextSlack, margin,inner_sub_right,real_inner_smul_right]
  ring

/-- In original coordinates the equality of all three transverse
sections is needed only through these two inclusions. -/
def SectionInclusions (i j : ι) (s : ℝ) : Prop :=
  ∀ x, margin (A i) (A j) x = s →
    let b (k : Rival i j) := margin (A i) (A k.val) x
    let c (k : Rival i j) := nextSlack (A i) (A j) (A k.val) x s
    ((∀ k, 0 ≤ b k) → ∀ k, 0 ≤ c k) ∧
    ((∀ k, 0 ≤ b k + c k) → ∀ k, 0 ≤ b k)

def StrictSection (i j : ι) (s : ℝ) : Prop :=
  ∃ x, margin (A i) (A j) x = s ∧ ∀ k : Rival i j, 0 < margin (A i) (A k.val) x

variable [Finite ι]

theorem patch {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hinj : Function.Injective A)
    (fij : Facet A i j) (fik : Facet A i k) (fjk : Facet A j k)
    (he : ∀ s, 0 < s → StrictSection A i j s → SectionInclusions A i j s) :
    ∃ s : ℝ, 0 < s ∧ s - 2*s / ‖A i-A j‖^2 * ⟪A i-A k,A i-A j⟫ = 0 := by
  obtain ⟨v,hv,hv'⟩ := direction A hij hik hjk hinj fij fik fjk
  obtain ⟨x,hx,hx'⟩ := fik
  let s := margin (A i) (A j) x
  have hs : 0 < s := hx' ⟨j,hij,hjk.symm⟩
  let y (t : ℝ) := x + t • v
  have hy (t : ℝ) : margin (A i) (A j) (y t) = s := by
    unfold y
    rw [margin_line,hv,mul_zero,add_zero]
  let a : Rival i j := ⟨k,hik,hjk⟩
  let b (r : Rival i j) (t : ℝ) := margin (A i) (A r.val) (y t)
  let c (r : Rival i j) (t : ℝ) := nextSlack (A i) (A j) (A r.val) (y t) s
  have ba (t : ℝ) : b a t = t * ⟪A i-A k,v⟫ := by
    unfold b a y
    simp only [margin_line,hx,zero_add]
  have bz : b a 0 = 0 := by rw [ba,zero_mul]
  have bpos (r : Rival i j) (hr : r ≠ a) : 0 < b r 0 := by
    have hkr : k ≠ r.val := fun h => hr (Subtype.ext h.symm)
    simpa [b,y] using hx' ⟨r.val,r.property.1,hkr⟩
  have cb (r : Rival i j) : Continuous (b r) := by
    unfold b y
    simp only [margin_line]
    fun_prop
  have cc (r : Rival i j) : Continuous (c r) := by
    unfold c y
    simp only [next_formula, margin_line]
    fun_prop
  have hsmall : ∀ᶠ t in 𝓝 (0:ℝ), ∀ r, r ≠ a → 0 < b r t := by
    rw [eventually_all]
    intro r
    by_cases hr : r = a
    · exact Eventually.of_forall fun _ h => False.elim (h hr)
    · exact ((cb r).continuousAt.eventually (lt_mem_nhds (bpos r hr))).mono
        fun _ ht _ => ht
  have hstrict : StrictSection A i j s := by
    obtain ⟨t,ht,ht'⟩ :=
      ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
        (hsmall.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨y t,hy t,fun r => ?_⟩
    by_cases hr : r = a
    · subst r
      change 0 < b a t
      rw [ba]
      exact mul_pos ht hv'
    exact ht' r hr
  have hbd : ¬ ∀ᶠ t in 𝓝 (0:ℝ), ∀ r, 0 ≤ b r t := by
    intro h
    obtain ⟨t,ht,ht'⟩ :=
      ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Iio 0)).and
        (h.filter_mono nhdsWithin_le_nhds)).exists
    have hn := ht' a
    rw [ba] at hn
    exact (not_lt.mpr hn) (mul_neg_of_neg_of_pos ht hv')
  have heq := he s hs hstrict
  have hb (r : Rival i j) : 0 ≤ b r 0 := by
    by_cases hr : r = a
    · rw [hr,bz]
    · exact (bpos r hr).le
  have hc : ∀ r, 0 ≤ c r 0 := (heq _ (hy 0)).1 hb
  have he' := transfer_tight b c 0 a (fun r => ((cb r).add (cc r)).continuousAt)
    bz bpos hc hbd (fun t => (heq _ (hy t)).2)
  refine ⟨s, hs, ?_⟩
  simpa [c, a, y, next_formula, hx] using he'

end Lloyd.Geometry
#print axioms Lloyd.Geometry.transverse
#print axioms Lloyd.Geometry.patch
