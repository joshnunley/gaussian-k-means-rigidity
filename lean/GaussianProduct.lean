import GaussianTransport
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set Filter Topology MeasureTheory
open scoped BigOperators
noncomputable section
namespace Lloyd.Gauss

abbrev Coord (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def bell (x : ℝ) := Real.exp (-(1/2)*x^2)
def weight (x : Coord n) := ∏ i, bell (x i)

theorem bell_int : Integrable bell := integrable_exp_neg_mul_sq (by norm_num)
theorem bell_pos (x : ℝ) : 0 < bell x := Real.exp_pos _
theorem bell_le (x : ℝ) : bell x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

theorem weight_pos (x : Coord n) : 0 < weight x :=
  Finset.prod_pos fun i _ => bell_pos (x i)

theorem weight_int : Integrable (weight (n:=n)) :=
  Integrable.fintype_prod (μ:=fun _ : Fin n => volume) (f:=fun _ => bell) (fun _ => bell_int)

structure Small (f : Coord n → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x, 0 < f x
  bound : ∀ x, f x ≤ weight x

theorem Small.int {f : Coord n → ℝ} (hf : Small f) : Integrable f := by
  refine weight_int.mono' hf.cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hf.pos x).le]
  exact hf.bound x

def join (t : ℝ) (x : Coord n) : Coord (n+1) := Fin.cons t x

theorem joint : Continuous (fun p : ℝ × Coord n => join p.1 p.2) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases
  · simp only [join,Fin.cons_zero]; exact continuous_fst
  · simp only [join,Fin.cons_succ]; exact (continuous_apply _).comp continuous_snd

theorem weight_succ (t : ℝ) (x : Coord n) :
    weight (join t x) = bell t * weight x := by
  simp only [weight,Fin.prod_univ_succ,join,Fin.cons_zero,Fin.cons_succ]

def row (f : Coord (n+1) → ℝ) (t : ℝ) (x : Coord n) := f (join t x)
def sectionMass (f : Coord (n+1) → ℝ) (t : ℝ) := ∫ x, row f t x

variable {f : Coord (n+1) → ℝ}

theorem Small.row_small (hf : Small f) (t : ℝ) : Small (row f t) := by
  refine ⟨hf.cont.comp (joint.comp (continuous_const.prodMk continuous_id)),
    fun x => hf.pos _,fun x => (hf.bound _).trans ?_⟩
  rw [weight_succ]
  exact mul_le_of_le_one_left (weight_pos _).le (bell_le t)

theorem rewrite_prod (f : Coord (n+1) → ℝ) (hi : Integrable f) :
    Integrable (fun p : ℝ × Coord n => row f p.1 p.2) (volume.prod volume) ∧
    (∫ x, f x) = ∫ p : ℝ × Coord n, row f p.1 p.2 ∂volume.prod volume := by
  let e : ℝ × Coord n ≃ᵐ Coord (n+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
  have hm : MeasurePreserving e (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have he : (fun p : ℝ × Coord n => row f p.1 p.2) = f ∘ e := by
    funext p
    exact congrArg f (Fin.insertNth_zero' p.1 p.2).symm
  rw [he]
  exact ⟨hm.integrable_comp_of_integrable hi,(hm.integral_comp' f).symm⟩

theorem Small.factor (hf : Small f) : (∫ x, f x) = mass (sectionMass f) :=
  (rewrite_prod f hf.int).2.trans (integral_prod _ (rewrite_prod f hf.int).1)

theorem Small.line (hf : Small f) : Line (sectionMass f) := by
  refine ⟨?_,?_,(rewrite_prod f hf.int).1.integral_prod_left⟩
  · refine continuous_of_dominated (F:=row f) (fun t => (hf.row_small t).cont.aestronglyMeasurable)
      (fun t => Eventually.of_forall fun x => ?_) weight_int (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg ((hf.row_small t).pos x).le]
      exact (hf.row_small t).bound x
    exact hf.cont.comp (joint.comp (continuous_id.prodMk continuous_const))
  intro t
  have ht := hf.row_small t
  exact integral_pos_of_integrable_nonneg_nonzero ht.cont ht.int (fun x => (ht.pos x).le)
    (ht.pos 0).ne'

end Lloyd.Gauss
#print axioms Lloyd.Gauss.Small.factor
#print axioms Lloyd.Gauss.Small.line
