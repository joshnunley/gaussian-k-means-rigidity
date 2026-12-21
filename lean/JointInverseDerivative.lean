import JointFiniteTrial
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Filter Topology
variable {f : ℝ → Matrix ι ι ℝ} {t : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem entry_limit {α : Type} {L : Filter α} {g : α → Matrix ι ι ℝ} :
    Tendsto g L (𝓝 A) ↔ ∀ i j, Tendsto (fun s => g s i j) L (𝓝 (A i j)) := by
  have aux (u : α → ι → ι → ℝ) (v : ι → ι → ℝ) :
      Tendsto u L (𝓝 v) ↔ ∀ i j, Tendsto (fun s => u s i j) L (𝓝 (v i j)) := by
    simp_rw [tendsto_pi_nhds]
  exact aux (fun s i j => g s i j) (fun i j => A i j)

theorem inv_limit {α : Type} {L : Filter α} {g : α → Matrix ι ι ℝ}
    (ht : Tendsto g L (𝓝 A)) (hu : A.det ≠ 0) :
    Tendsto (fun s => (g s)⁻¹) L (𝓝 A⁻¹) := by
  refine (continuousAt_matrix_inv A ?_).tendsto.comp ht
  rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ hu

theorem inverse_diff (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    A⁻¹-B⁻¹ = -(A⁻¹*(A-B)*B⁻¹) := by
  rw [mul_sub,sub_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.mul_assoc A⁻¹ B B⁻¹, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
      one_mul,mul_one,neg_sub]

namespace matDeriv

omit [Fintype ι] [DecidableEq ι] in
theorem cont (hf : matDeriv f A t) : ContinuousAt f t :=
  entry_limit.mpr fun i j => (hf i j).continuousAt

omit [Fintype ι] [DecidableEq ι] in
theorem slope (hf : matDeriv f A t) :
    Tendsto (fun h : ℝ => h⁻¹ • (f (t+h) - f t)) (𝓝[≠] 0) (𝓝 A) :=
  entry_limit.mpr fun i j => (hf i j).tendsto_slope_zero

theorem inv (hf : matDeriv f A t) (hu : (f t).det ≠ 0) :
    matDeriv (fun s => (f s)⁻¹) (-((f t)⁻¹*A*(f t)⁻¹)) t := by
  have ht : Tendsto (fun h : ℝ => t+h) (𝓝[≠] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ)))
  have h := (((inv_limit (hf.cont.tendsto.comp ht) hu).mul hf.slope).mul
    (tendsto_const_nhds (x := (f t)⁻¹))).neg
  have he : ∀ᶠ v in 𝓝[≠] (0 : ℝ), (f (t+v)).det ≠ 0 :=
    ((hf.det hu).continuousAt.tendsto.comp ht).eventually (eventually_ne_nhds hu)
  have hd : Tendsto (fun s : ℝ => s⁻¹ • ((f (t+s))⁻¹-(f t)⁻¹)) (𝓝[≠] 0)
      (𝓝 (-((f t)⁻¹*A*(f t)⁻¹))) := by
    apply h.congr'
    filter_upwards [he] with v hv
    simp only [Function.comp_apply,inverse_diff hv hu,Matrix.mul_smul,Matrix.smul_mul,smul_neg]
  exact fun i j => hasDerivAt_iff_tendsto_slope_zero.mpr (entry_limit.mp hd i j)

end matDeriv
end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.matDeriv.inv
