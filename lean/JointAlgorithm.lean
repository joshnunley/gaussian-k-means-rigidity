import AccessReach
import JointSample
/-! Adaptive algorithms that see the sample only through matrix products. -/
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

/-- Replies `X V` and `Xᵀ H` of the rounds so far. -/
abbrev Replies (n d w : ℕ) := (ℕ → Matrix (Fin n) (Fin w) ℝ) × (ℕ → Matrix (Fin d) (Fin w) ℝ)

/-- A deterministic adaptive algorithm for one sample matrix `X` with `n` rows and `d` columns.
In each round it first requests `X V` and then `Xᵀ H`, where `V` and `H` have `width` columns.
Every request is an arbitrary measurable function of all replies received before it. In the end
the algorithm returns a list of directions, an arbitrary measurable function of all replies. -/
structure Algorithm (n d : ℕ) (ι : Type) where
  rounds : ℕ
  width : ℕ
  forward : ℕ → Replies n d width → Matrix (Fin d) (Fin width) ℝ
  backward : ℕ → Replies n d width → Matrix (Fin n) (Fin width) ℝ
  pick : Replies n d width → ι → Space d
  forward_meas : ∀ j, Measurable (forward j)
  backward_meas : ∀ j, Measurable (backward j)
  pick_meas : ∀ i, Measurable (fun h => pick h i)

namespace Algorithm
variable {n d : ℕ} {ι : Type} (A : Algorithm n d ι)

/-- Number of requested products of the form `X v` or `Xᵀ w`. -/
def products : ℕ := 2*A.rounds*A.width

/-- Replies after the first request of round `j`. -/
def half (X : Matrix (Fin n) (Fin d) ℝ) (j : ℕ) (h : Replies n d A.width) : Replies n d A.width :=
  (Function.update h.1 j (X*A.forward j h),h.2)

/-- Replies after `j` rounds, starting from nothing. -/
def replies (X : Matrix (Fin n) (Fin d) ℝ) : ℕ → Replies n d A.width
  | 0 => (0,0)
  | j+1 => ((A.half X j (replies X j)).1,
      Function.update (A.half X j (replies X j)).2 j
        (Xᵀ*A.backward j (A.half X j (replies X j))))

/-- The matrix of a sample. -/
def rows (X : Sample n d) : Matrix (Fin n) (Fin d) ℝ := fun a j => X a j

/-- The returned list. -/
def run (X : Sample n d) : ι → Space d := A.pick (A.replies (rows X) A.rounds)

end Algorithm

open Access (Procedure)

/-- A procedure with a fixed seed, followed by fixed combinations of its frame. -/
def Algorithm.ofProcedure {Ω : Type} [MeasurableSpace Ω] {n d w r : ℕ} {ι : Type}
    (P : Procedure Ω n d w r) (ω : Ω) (m : ℕ) (c : ι → Fin r → ℝ) : Algorithm n d ι where
  rounds := m
  width := w
  forward j h := P.forward j (ω,h)
  backward j h := P.backward j (ω,h)
  pick h i := WithLp.toLp 2 (P.frame (ω,h) *ᵥ c i)
  forward_meas j := (P.forward_meas j).comp (measurable_const.prodMk measurable_id)
  backward_meas j := (P.backward_meas j).comp (measurable_const.prodMk measurable_id)
  pick_meas i := (by fun_prop : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → Space d)).comp
    (Access.Exposure.measurable_mvec (P.frame_meas.comp (measurable_const.prodMk measurable_id))
      measurable_const)

theorem Algorithm.run_ofProcedure {Ω : Type} [MeasurableSpace Ω] {n d w r : ℕ} {ι : Type}
    (P : Procedure Ω n d w r) (ω : Ω) (m : ℕ) (c : ι → Fin r → ℝ) (X : Sample n d) (i : ι) :
    (Algorithm.ofProcedure P ω m c).run X i =
      WithLp.toLp 2 (P.output m ω (Algorithm.rows X) *ᵥ c i) := by
  have h (j : ℕ) : (Algorithm.ofProcedure P ω m c).replies (Algorithm.rows X) j =
      P.replies ω (Algorithm.rows X) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Algorithm.replies,ih]
      rfl
  rw [Algorithm.run,h]
  rfl

/-- An algorithm that makes no request. -/
def Algorithm.fixed (n d : ℕ) {ι : Type} (v : ι → Space d) : Algorithm n d ι where
  rounds := 0
  width := 0
  forward _ _ := 0
  backward _ _ := 0
  pick _ := v
  forward_meas _ := measurable_const
  backward_meas _ := measurable_const
  pick_meas _ := measurable_const

/-- The rows of a sample are a matrix of independent standard normal entries. -/
theorem rows_law (n d : ℕ) : (dataLaw n d).map Algorithm.rows = Access.Exposure.gmat (Fin n) (Fin d) := by
  have h : (stdGaussian (Space d)).map (fun x : Space d => (fun j => x j : Fin d → ℝ)) =
      Access.Exposure.gv (Fin d) := by
    rw [←map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hp := Measure.pi_map_pi (μ := fun _ : Fin n => stdGaussian (Space d))
    (f := fun _ => fun x : Space d => (fun j => x j : Fin d → ℝ))
    fun _ => (by fun_prop : Measurable (fun x : Space d => (fun j => x j : Fin d → ℝ))).aemeasurable
  simp only [h] at hp
  exact hp

theorem rows_meas (n d : ℕ) : Measurable (Algorithm.rows : Sample n d → _) :=
  Access.Exposure.measurable_matrix fun a j => by unfold Algorithm.rows;fun_prop

end Lloyd.Joint
#print axioms Lloyd.Joint.Algorithm.run_ofProcedure
#print axioms Lloyd.Joint.rows_law
