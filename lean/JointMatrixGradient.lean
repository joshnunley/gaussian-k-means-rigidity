import JointReciprocal
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Filter Topology
variable {f : ℝ → Matrix ι ι ℝ} {t : ℝ}
variable {X Y Z P Q R T : Matrix ι ι ℝ} {w : ι → ℝ}


def Inside (P : Matrix ι ι ℝ) := ∀ i j, |P i j| < 1

def G (w : ι → ℝ) (P : Matrix ι ι ℝ) := Matrix.of (grad w P)

def H (w : ι → ℝ) (P : Matrix ι ι ℝ) :=
  Matrix.of fun i j => w i*w j*slopeK (P i j)

def tangent (w : ι → ℝ) (P X : Matrix ι ι ℝ) :=
  Matrix.of fun i j => H w P i j * X i j

def stiffness (w : ι → ℝ) (P T : Matrix ι ι ℝ) :=
  ∑ i, ∑ j, H w P i j * (T i j)^2

def dual (w : ι → ℝ) (P Z : Matrix ι ι ℝ) :=
  ∑ i, ∑ j, (Z i j)^2 / H w P i j

omit [Fintype ι] [DecidableEq ι] in
theorem Inside.mix (hP : Inside P) (hQ : Inside Q) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Inside ((1-t) • P + t • Q) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  have hm := max_lt (hP i j) (hQ i j)
  linarith only [hm,mul_le_mul_of_nonneg_left (le_max_left |P i j| |Q i j|)
    (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left (le_max_right |P i j| |Q i j|) ht.1]

omit [Fintype ι] [DecidableEq ι] in
theorem Inside.positive (hp : Inside P) (hw : ∀ i, 0 < w i) (i j : ι) :
    0 < H w P i j :=
  mul_pos (mul_pos (hw i) (hw j)) (slopeK_pos (hp i j))

omit [Fintype ι] [DecidableEq ι] in
theorem matDeriv.gradient (hf : matDeriv f X t) (ht : Inside (f t)) (w : ι → ℝ) :
    matDeriv (fun s => G w (f s)) (tangent w (f t) X) t := by
  intro i j
  simp only [G,grad,tangent,H,of_apply,mul_assoc]
  exact ((K_deriv (ht i j)).comp t (hf i j)).const_mul _ |>.const_mul _

omit [DecidableEq ι] in
theorem Young_dual (hp : Inside P) (hw : ∀ i, 0 < w i) (T Z : Matrix ι ι ℝ) :
    2*pairing T Z ≤ stiffness w P T + dual w P Z := by
  simp only [pairing,stiffness,dual,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := hp.positive hw i j
  field_simp
  nlinarith only [sq_nonneg (H w P i j*T i j-Z i j)]

omit [DecidableEq ι] in
theorem dual_tangent (hp : Inside P) (hw : ∀ i, 0 < w i) (X : Matrix ι ι ℝ) :
    dual w P (tangent w P X) = pairing X (tangent w P X) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [tangent,of_apply]
  have h := hp.positive hw i j
  field_simp

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.matDeriv.gradient
#print axioms Lloyd.Joint.Trial.Quad.Young_dual
