import JointSquareStep
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Heat
variable {d : ℕ} {κ : Type} [Fintype κ] {V : κ → ι → Space d}
    {F : Flow κ a} {D : κ → κ → ℝ} {c r : ℝ}

def potential (a : ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) :=
  energy A x - log A.det/(2*a)

theorem integrate_potential (ha : 0 < a) (hA : A.PosDef) (hB : B.PosDef)
    (hb : B = A+a • vecMulVec y y) {f : ℝ → ℝ} (hf : Integrable f γ)
    (h : ∀ z, f z ≤ exp (a*(k+potential a B (x+z • y)))) :
    (∫ z, f z ∂γ) ≤ exp (a*(k+potential a A x)) := by
  simp only [potential,←add_sub_assoc,show ∀ v : ℝ, k+v-log B.det/(2*a) =
    k-log B.det/(2*a)+v from fun v => by ring] at h
  refine (integrate hA hB hb hf h).trans_eq (congrArg exp ?_)
  unfold potential
  field_simp
  ring

abbrev Rows (ι : Type) (d : ℕ) := Fin d → ι → ℝ
abbrev Profile (ι : Type) (d : ℕ) := Fin d → Matrix ι ι ℝ

def dir (V : κ → ι → Space d) (k : Fin d) (y : ι → ℝ) (s : κ) :=
  √(d:ℝ) * (y ⬝ᵥ fun i => V s i k)

def input (V : κ → ι → Space d) (W : Rows ι d) := ∑ k, dir V k (W k)

omit [DecidableEq ι] [Fintype κ] in
theorem dir_add (V : κ → ι → Space d) (k : Fin d) (x y : ι → ℝ) (z : ℝ) :
    dir V k (x+z • y) = dir V k x + z • dir V k y := by
  ext s
  simp only [dir,add_dotProduct,smul_dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [DecidableEq ι] [Fintype κ] in
theorem input_update (V : κ → ι → Space d) (W : Rows ι d) (k : Fin d) (y : ι → ℝ) (z : ℝ) :
    input V (Function.update W k (W k+z • y)) = input V W + z • dir V k y := by
  have he (i : Fin d) : dir V i (Function.update W k (W k+z • y) i) =
      dir V i (W i) + if i = k then z • dir V k y else 0 := by
    by_cases h : i = k
    · subst i;simp [dir_add]
    simp [h]
  simp [input,he,sum_add_distrib]

def Cap (V : κ → ι → Space d) (F : Flow κ a) (M : Profile ι d) (r : ℝ) :=
  ∀ W : Rows ι d, F.f 0 (input V W) ≤ exp (a*(r+∑ k, potential a (M k) (W k)))

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.integrate_potential
