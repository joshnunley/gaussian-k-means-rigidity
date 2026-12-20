import GaussianObjective
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype ι] [Nonempty ι] {A : ι → E}

theorem unique_peak {x a : E} (h : x ≠ a) : score a x < score x x := by
  rw [← sub_pos,← margin_score,self_margin]
  exact div_pos (sq_pos_of_pos (length_pos h)) (by norm_num)

theorem new_peak {x : E} (hx : x ∉ Set.range A) : topScore A 0 x < score x x := by
  obtain ⟨i,he⟩ := top_attained A 0 x
  rw [he,Pi.zero_apply,add_zero]
  exact unique_peak (fun h => hx ⟨i,h.symm⟩)

omit [Fintype ι] [Nonempty ι] [InnerProductSpace ℝ E] in
theorem update_cont [DecidableEq ι] (A : ι → E) (i : ι) :
    Continuous (Function.update A i) := by
  apply continuous_pi
  intro j
  by_cases h : j=i
  · subst j; simp only [Function.update_self]; exact continuous_id
  simp only [Function.update_of_ne h]
  exact continuous_const

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem gain_strict {κ : Type*} [Fintype κ] [Nonempty κ] {B : κ → E}
    (h : ∀ x, topScore A 0 x ≤ topScore B 0 x) {x : E}
    (hx : topScore A 0 x < topScore B 0 x) : gain A < gain B := by
  have hi := (top_int B 0).sub (top_int A 0)
  have hc := (kernel_cont.mul (top_continuous B 0)).sub (kernel_cont.mul (top_continuous A 0))
  have hp := integral_pos_of_integrable_nonneg_nonzero hc hi
    (fun y => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h y) (kernel_pos y).le))
    (x:=x) (sub_pos.mpr (mul_lt_mul_of_pos_left hx (kernel_pos x))).ne'
  simp only [Pi.sub_apply,Pi.mul_apply] at hp
  rw [integral_sub (top_int ..) (top_int ..),sub_pos] at hp
  exact div_lt_div_of_pos_right hp (normalizer_pos E)

theorem replace_duplicate [DecidableEq ι] {i j : ι} (hij : i ≠ j) (he : A i = A j)
    {x : E} (hx : x ∉ Set.range A) : gain A < gain (Function.update A i x) := by
  let B := Function.update A i x
  apply gain_strict (x:=x)
  · intro y
    refine top_le fun k => ?_
    rw [Pi.zero_apply,add_zero]
    by_cases hk : k=i
    · rw [hk,he,← Function.update_of_ne hij.symm x A]
      exact le_top_zero B y j
    rw [← Function.update_of_ne hk x A]
    exact le_top_zero B y k
  refine (new_peak hx).trans_le ?_
  have hs := le_top_zero B x i
  simpa only [B,Function.update_self] using hs

theorem distinct_local [Nontrivial E] (hm : IsLocalMax gain A) : Function.Injective A := by
  classical
  intro i j he
  by_contra hij
  have ht : Tendsto (Function.update A i) (𝓝 (A i)) (𝓝 A) := by
    simpa only [Function.update_eq_self] using (update_cont A i).continuousAt (x:=A i) |>.tendsto
  have hn : {x | gain (Function.update A i x) ≤ gain A} ∈ 𝓝 (A i) :=
    ht.eventually hm
  obtain ⟨x,hx,hout⟩ := (infinite_of_mem_nhds _ hn).exists_notMem_finite (Set.finite_range A)
  exact not_le.mpr (replace_duplicate hij he hout) hx

end Lloyd.Geometry
#print axioms Lloyd.Geometry.distinct_local
