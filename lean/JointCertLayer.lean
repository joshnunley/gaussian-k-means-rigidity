import JointCert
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

theorem Cert.rate (h : Cert V w β a Q A z) (hw : ∀ i, 0 ≤ w i)
    (hq : ∀ i j, |Q i j| ≤ 1) (hv : ∀ s i, ‖V s i‖ = 1)
    (ha : 0 < a) (hp : 0 < p) (hp' : p ≤ 1) :
    Cert V w β (p*a) Q A z := by
  obtain ⟨G,L,hf,ht,hg⟩ := h
  have he (i j : κ) : -((d:ℝ)*theta w Q) ≤ residual V w Q i j := by
    rw [residual,←mul_neg]
    exact mul_le_mul_of_nonneg_left (cost_support hw (cross_bound (hv i) (hv j)) hq)
      (Nat.cast_nonneg _)
  refine ⟨G.raise ha hp,L,fun x => ?_,?_,hg.power ha hp⟩
  · change (G.f (π/2) x)^p = _
    rw [hf,fraction,fraction,←rpow_mul (show 0 ≤ part (β • x) from sum_nonneg fun _ _ => (exp_pos _).le),
      show a/β*p = p*a/β by ring]
  have h' := ht.rate ha hp hp' he
  convert h' using 1
  ring

theorem Cert.lower (h : Cert V w β a Q A z) (hw : ∀ i, 0 ≤ w i)
    (hq : ∀ i j, |Q i j| ≤ 1) (hv : ∀ s i, ‖V s i‖ = 1)
    (hb : 0 < b) (ha : b ≤ a) : Cert V w β b Q A z := by
  have hp := hb.trans_le ha
  simpa only [div_mul_cancel₀ _ hp.ne'] using
    h.rate hw hq hv hp (div_pos hb hp) ((div_le_one hp).mpr ha)

def layerCost (w : ι → ℝ) (a : ℝ) (Q R : ι → ι → ℝ) (A B : Matrix ι ι ℝ) :=
  (log B.det-log A.det)/a - a*(theta w R-theta w Q)

theorem Cert.integrate (h : Cert V w β a R B z) (ha : 0 < a) (hA : A.PosDef)
    (hs : Sym (bump w Q R)) (hu : PSD (bump w Q R))
    (hb : B = A+a • Matrix.of (bump w Q R)) :
    Cert V w β a Q A (z+layerCost w a Q R A B) := by
  obtain ⟨G,L,hf,ht,hg⟩ := h
  obtain ⟨J,hJ,hj,hb'⟩ := hg.layer ht ha hA hs hu hb
  rw [residual_add] at hj
  refine ⟨J,L+(log B.det-log A.det)/(2*a),fun x => ?_,?_,?_⟩
  · rw [hJ,hf]
  · convert hj using 1
    unfold layerCost;ring
  rw [mul_add];exact hb'

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Cert.lower
#print axioms Lloyd.Joint.Trial.Quad.Cert.integrate
