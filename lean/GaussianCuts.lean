import GaussianApproximation
import Mathlib.Analysis.LocallyConvex.Separation

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A B C : Set E} {r : ℝ}

theorem amount_mono (h : A ⊆ B) : amount A ≤ amount B :=
  setIntegral_mono_set kernel_int.integrableOn
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall fun _ => @h _)

theorem amount_iff : 0 < amount A ↔ 0 < volume A := by
  have h : Function.support (kernel : E → ℝ) = univ := by
    ext x
    exact iff_of_true (Real.exp_pos _).ne' (mem_univ x)
  rw [amount,setIntegral_pos_iff_support_of_nonneg_ae (f:=kernel) (s:=A) (μ:=volume)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) kernel_int.integrableOn,h,univ_inter]

theorem amount_open (ha : IsOpen A) (hne : A.Nonempty) :
    0 < amount A := amount_iff.mpr (ha.measure_pos _ hne)

theorem dense_interior (ca : Convex ℝ A) (pa : 0 < amount A) :
    A ⊆ closure (interior A) := by
  have h : (interior A).Nonempty := by
    by_contra! hn
    have h0 := ca.addHaar_frontier volume
    rw [frontier,hn,sdiff_empty] at h0
    exact (amount_iff.mp pa).ne' (measure_mono_null subset_closure h0)
  rw [ca.closure_interior_eq_closure_of_nonempty_interior h]
  exact subset_closure

theorem hits_open (ca : Convex ℝ A) (pa : 0 < amount A) (hb : IsOpen B)
    (hn : (A ∩ B).Nonempty) : 0 < amount (A ∩ B) := by
  obtain ⟨x,hx,hx'⟩ := hn
  have he := mem_closure_iff.mp (dense_interior ca pa hx) B hb hx'
  rw [inter_comm] at he
  exact (amount_open (isOpen_interior.inter hb) he).trans_le
    (amount_mono (inter_subset_inter interior_subset (Subset.refl _)))

theorem equal_of_mass (ca : Convex ℝ A) (pa : 0 < amount A) (hb : IsClosed B)
    (h : B ⊆ A) (he : amount A = amount B) : A = B := by
  apply Subset.antisymm _ h
  intro x hx
  by_contra hn
  have hp := hits_open ca pa hb.isOpen_compl ⟨x,hx,hn⟩
  have hu : amount (B ∪ (A ∩ Bᶜ)) = amount B + amount (A ∩ Bᶜ) := by
    rw [union_comm,add_comm]
    exact setIntegral_union (disjoint_compl_right.mono_right inter_subset_right).symm
      hb.measurableSet kernel_int.integrableOn kernel_int.integrableOn
  have hlo := amount_mono (union_subset h (inter_subset_left (t:=Bᶜ)))
  linarith only [hu,hlo,he,hp]

variable (L : E →L[ℝ] ℝ)

def high (L : E →L[ℝ] ℝ) (A : Set E) (s : ℝ) := A ∩ {x | s ≤ L x}
def low (L : E →L[ℝ] ℝ) (A : Set E) (s : ℝ) := A ∩ {x | L x ≤ s}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem high_closed (ha : IsClosed A) (s : ℝ) : IsClosed (high L A s) :=
  ha.inter (isClosed_le continuous_const L.continuous)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem low_closed (ha : IsClosed A) (s : ℝ) : IsClosed (low L A s) :=
  ha.inter (isClosed_le L.continuous continuous_const)

theorem flat_null (hne : L ≠ 0) (s : ℝ) : volume {x | L x = s} = 0 := by
  let Z : AffineSubspace ℝ E :=
    { carrier := {x | L x = s}
      smul_vsub_vadd_mem' := by
        intro t x y z
        change L x = s → L y = s → L z = s → L (t • (x-y) + z) = s
        intro hx hy hz
        rw [map_add,map_smul,map_sub,hx,hy,hz,sub_self,smul_zero,zero_add] }
  apply Measure.addHaar_affineSubspace volume Z
  intro he
  have ht (x : E) : L x = s := by
    change x ∈ Z
    rw [he]
    exact AffineSubspace.mem_top ℝ E x
  apply hne
  ext x
  simpa using (ht x).trans (ht 0).symm

theorem cut_sum (hne : L ≠ 0) (ha : IsClosed A) (s : ℝ) :
    amount (low L A s) + amount (high L A s) = amount A := by
  have hd : AEDisjoint volume (low L A s) (high L A s) := by
    apply measure_mono_null _ (flat_null L hne s)
    exact fun _ hx => le_antisymm hx.1.2 hx.2.2
  have hu : low L A s ∪ high L A s = A := by
    ext x
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (le_total (L x) s).imp (fun he => ⟨h,he⟩) (fun he => ⟨h,he⟩)⟩
  unfold amount
  rw [← setIntegral_union₀ hd (high_closed L ha s).measurableSet.nullMeasurableSet
    kernel_int.integrableOn kernel_int.integrableOn,hu]

end Lloyd.Gauss
#print axioms Lloyd.Gauss.flat_null
#print axioms Lloyd.Gauss.cut_sum
