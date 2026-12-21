import JointCertLayer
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
variable {w : ι → ℝ} {P Q R : ι → ι → ℝ} {H η β p : ℝ}

def slack (w : ι → ℝ) (β H η : ℝ) (A : Matrix ι ι ℝ) :=
  2*(H/β) + η*(mass A+2*β*(∑ i, w i)^2)

theorem cert_start [Nonempty κ] (hb : 0 < β) (hA : A.PosDef)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, |P i j| ≤ 1)
    (hc : (Fintype.card κ:ℝ) ≤ exp (d*H)) (hv : ∀ s, V s ∈ window P η d) :
    Cert V w β β P A (pairing P A + slack w β H η A) := by
  classical
  let L := (pairing P A + η*mass A)/2 + H/β
  refine ⟨leaf κ hb,L,fun x => ?_,?_,leaf_budget hb hA hc hv⟩
  · rw [fraction,div_self hb.ne',rpow_one];rfl
  let e := (d:ℝ)*((∑ i, w i)^2*(2*η) - theta w P)
  have he (s : κ) : residual V w P s s ≤ e := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact le_sub_iff_add_le.mpr (cost_window hw (cross_bound (hv s).1 (hv s).1) hp (hv s).2)
  convert leaf_test hb he using 1
  unfold slack L e
  ring

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.cert_start
