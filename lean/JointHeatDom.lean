import JointHeatIBP
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {X : Type} [TopologicalSpace X] {f g : X → ℝ → ℝ}

structure Regular (f : X → ℝ → ℝ) : Prop where
  cont : ∀ z, Continuous (fun x => f x z)
  slice : ∀ x, Continuous (f x)
  bound : ∀ x, ∃ A B : ℝ, 0 ≤ A ∧ ∀ᶠ r in 𝓝 x, ∀ z, |f r z| ≤ A*exp (B*|z|)

namespace Regular
theorem int (hf : Regular f) (x : X) : Integrable (f x) γ := by
  obtain ⟨A,B,_,h⟩ := hf.bound x
  exact ((integrable_exp_abs B).const_mul A).mono' (hf.slice x).aestronglyMeasurable
    (Eventually.of_forall fun z => (Real.norm_eq_abs _).le.trans (h.self_of_nhds z))

theorem continuous [FirstCountableTopology X] (hf : Regular f) :
    Continuous (fun x => ∫ z, f x z ∂γ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨A,B,_,h⟩ := hf.bound x
  apply continuousAt_of_dominated (F := f)
    (Eventually.of_forall (fun r => (hf.slice r).aestronglyMeasurable)) _
    ((integrable_exp_abs B).const_mul A)
    (Eventually.of_forall fun z => (hf.cont z).continuousAt)
  filter_upwards [h] with r hr
  exact Eventually.of_forall fun z => (Real.norm_eq_abs _).le.trans (hr z)

theorem deriv {f g : ℝ → ℝ → ℝ} (hf : Regular f) (hg : Regular g)
    (hd : ∀ z r, HasDerivAt (fun s => f s z) (g r z) r) (r : ℝ) :
    HasDerivAt (fun s => ∫ z, f s z ∂γ) (∫ z, g r z ∂γ) r := by
  obtain ⟨A,B,_,h⟩ := hg.bound r
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (show {s | ∀ z, |g s z| ≤ A*exp (B*|z|)} ∈ 𝓝 r from h)
    (Eventually.of_forall fun s => (hf.slice s).aestronglyMeasurable)
    (hf.int r) (hg.slice r).aestronglyMeasurable
    (Eventually.of_forall fun z s hs => (Real.norm_eq_abs _).le.trans (hs z))
    ((integrable_exp_abs B).const_mul A)
    (Eventually.of_forall fun z s _ => hd z s)).2

theorem comp {Y : Type} [TopologicalSpace Y] {u : Y → X} (hf : Regular f)
    (hu : Continuous u) : Regular (fun r z => f (u r) z) := by
  refine ⟨fun z => (hf.cont z).comp hu,fun r => hf.slice _,fun r => ?_⟩
  obtain ⟨A,B,hA,h⟩ := hf.bound (u r)
  exact ⟨A,B,hA,hu.continuousAt.eventually h⟩

theorem scalar {u : X → ℝ} (hu : Continuous u) : Regular (fun x (_ : ℝ) => u x) := by
  refine ⟨fun _ => hu,fun _ => continuous_const,fun r => ?_⟩
  refine ⟨|u r|+1,0,by positivity,?_⟩
  filter_upwards [hu.abs.continuousAt.eventually
    (ge_mem_nhds (show |u r| < |u r|+1 by linarith))] with s hs z
  simpa using (show |u s| ≤ |u r|+1 from hs)

theorem normal : Regular (fun (_ : X) (z : ℝ) => z) := by
  refine ⟨fun _ => continuous_const,fun _ => continuous_id,fun r =>
    ⟨1,1,zero_le_one,Eventually.of_forall fun s z => ?_⟩⟩
  simpa only [one_mul] using (show |z| ≤ exp |z| by linarith only [add_one_le_exp |z|])

end Regular
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Regular.deriv
