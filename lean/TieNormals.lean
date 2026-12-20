import TieContent

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem self_margin (a b : E) : margin a b a = ‖a-b‖^2/2 := by
  rw [margin,inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm a b]
  ring

/-- At zero offsets a disappearing transverse normal cannot create
a positive-measure triple tie. Collinear triples are allowed. -/
theorem no_coincidence {a b c y : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hn : transverseNormal a b c = 0) : rowSlack a b c 0 0 y ≠ 0 := by
  intro h
  let q := ⟪a-c,a-b⟫ / ‖a-b‖^2
  have he : a-c = q • (a-b) := sub_eq_zero.mp hn
  let z := projectTie a b 0 0 y
  have h₁ : margin a b z = 0 := (projected_margin hab 0 0 y).trans (sub_zero _)
  have h₂ : margin a c z = 0 := by simpa only [rowSlack,add_zero] using h
  have hl : margin a c a = q * margin a b a := by
    rw [margin,margin,he,real_inner_smul_left]
    rw [margin,he,real_inner_smul_left] at h₂
    rw [margin] at h₁
    linarith only [h₂,congrArg (fun x => q*x) h₁]
  rw [self_margin,self_margin,he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hl
  have hq : q*(q-1) * ‖a-b‖^2 = 0 := by linarith only [hl]
  have hm := (mul_eq_zero.mp hq).resolve_right
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)))
  rcases mul_eq_zero.mp hm with hz|hz
  · rw [hz,zero_smul] at he
    exact hac (sub_eq_zero.mp he)
  rw [sub_eq_zero.mp hz,one_smul] at he
  exact hbc (sub_right_inj.mp he).symm

theorem normal_ne {A : ι → E} {i j : ι} (hij : i ≠ j)
    (fac : ∀ r s, r ≠ s → Facet A r s) (k : Rival i j) :
    transverseNormal (A i) (A j) (A k.val) ≠ 0 := by
  apply sub_ne_zero.mpr
  exact transverse A hij k.property.1 k.property.2 (fac i j hij) (fac _ _ k.property.1)
    (fac _ _ k.property.2) _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {a b c : E} {v w : ℝ}

theorem row_ae (hn : transverseNormal a b c ≠ 0 ∨
    (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v=0 ∧ w=0)) :
    ∀ᵐ y ∂volume, rowSlack a b c v w y ≠ 0 := by
  by_cases h : transverseNormal a b c = 0
  · obtain ⟨h₁,h₂,h₃,rfl,rfl⟩ := hn.resolve_left (not_not.mpr h)
    exact Eventually.of_forall fun _ => no_coincidence h₁ h₂ h₃ h
  let L : E →L[ℝ] ℝ := innerSL ℝ (transverseNormal a b c)
  have hL : L ≠ 0 := by
    intro he
    have h₀ := congrArg (fun f : E →L[ℝ] ℝ => f (transverseNormal a b c)) he
    exact (real_inner_self_pos.mpr h).ne' h₀
  rw [ae_iff]
  refine measure_mono_null ?_ (flat_null L hL (-rowSlack a b c v w 0))
  intro x hx
  have hh := not_not.mp hx
  rw [row_linear] at hh
  exact eq_neg_of_add_eq_zero_left hh

variable [Finite ι] {A : ι → E} {i j : ι}

def RegularRows (A : ι → E) (i j : ι) (v w : ℝ) : Prop :=
  ∀ᵐ y ∂volume, ∀ k : Rival i j, rowSlack (A i) (A j) (A k.val) v w y ≠ 0

theorem regular_zero (hinj : Function.Injective A) (hij : i ≠ j) :
    RegularRows A i j 0 0 := by
  refine ae_all_iff.mpr fun k => row_ae (Or.inr ?_)
  exact ⟨hinj.ne hij,hinj.ne k.property.1,hinj.ne k.property.2,rfl,rfl⟩

theorem regular_all (hij : i ≠ j) (fac : ∀ r s, r ≠ s → Facet A r s) (v w : ℝ) :
    RegularRows A i j v w :=
  ae_all_iff.mpr fun k => row_ae (Or.inl (normal_ne hij fac k))

theorem patch_from_content (hinj : Function.Injective A) (hij : i ≠ j)
    (hp : 0 < content A i j 0 0) : Facet A i j := by
  have hne : 0 < volume (cylinder A i j 0 0) := amount_iff.mp (content_pos_iff.mp hp)
  have hreg := regular_zero hinj hij
  have hex : ∃ y ∈ cylinder A i j 0 0, ∀ k : Rival i j,
      rowSlack (A i) (A j) (A k.val) 0 0 y ≠ 0 := by
    by_contra! hn
    exact hne.ne' (measure_mono_null (fun y hy => fun hall => by obtain ⟨k,hk⟩ := hn y hy; exact hall k hk) (ae_iff.mp hreg))
  obtain ⟨y,hy,hr⟩ := hex
  refine ⟨projectTie (A i) (A j) 0 0 y,
    (projected_margin (hinj.ne hij) 0 0 y).trans (sub_zero _),fun k => ?_⟩
  simpa only [rowSlack,add_zero] using lt_of_le_of_ne (hy k) (hr k).symm

end Lloyd.Geometry
#print axioms Lloyd.Geometry.regular_zero
#print axioms Lloyd.Geometry.regular_all
#print axioms Lloyd.Geometry.patch_from_content
