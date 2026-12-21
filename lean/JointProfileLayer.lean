import JointProfileSum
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

variable {U : ι → ι → ℝ}

omit [DecidableEq ι] in
theorem layer_factor (hs : Sym U) (hu : PSD U) :
    ∃ Y : ι → ι → ℝ, Matrix.of U = layer Y univ := by
  obtain ⟨v,hv⟩ := factor_euclidean hs hu
  refine ⟨fun i j => v j i,?_⟩
  ext i j
  simp only [Matrix.of_apply,←hv i j,layer,Matrix.sum_apply,vecMulVec,PiLp.inner_apply,
    show ∀ a b : ℝ, ⟪a,b⟫ = b*a from fun _ _ => rfl]
  exact sum_congr rfl fun k _ => mul_comm _ _

def Budget (V : κ → ι → Space d) (F : Flow κ a) (A : Matrix ι ι ℝ) (r : ℝ) :=
  ∀ W : Rows ι d, F.f 0 (input V W) ≤ exp (a*(r + ∑ k, energy A (W k)))

theorem budget_iff :
    Budget V F A r ↔ Cap V F (fun _ => A) (r + d*(log A.det/(2*a))) := by
  simp only [Budget,Cap,potential,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he (t : ℝ) : r+d*(log A.det/(2*a))+(t-d*(log A.det/(2*a))) = r+t := by ring
  simp only [he]

theorem Budget.layer (h : Budget V F B r) (ht : F.Test D c) (ha : 0 < a) (hA : A.PosDef)
    (hs : Sym U) (hu : PSD U) (hb : B = A+a • Matrix.of U) :
    ∃ G : Flow κ a, G.f (π/2) = F.f (π/2) ∧ G.Test (D+cov V (Matrix.of U)) c ∧
      Budget V G A (r + d*((log B.det-log A.det)/(2*a))) := by
  have hv := budget_iff.mp h
  obtain ⟨Y,hY⟩ := layer_factor hs hu
  have he : Cap V F (fun _ => A+a • Quad.layer Y univ) (r+d*(log B.det/(2*a))) := by
    rw [←hY,←hb]
    exact hv
  obtain ⟨G,hg,hg',hc⟩ := Cap.restore_sum Y univ he ht ha hA
  rw [←hY] at hg'
  refine ⟨G,hg,hg',budget_iff.mpr ?_⟩
  rw [show r+d*((log B.det-log A.det)/(2*a))+d*(log A.det/(2*a)) =
    r+d*(log B.det/(2*a)) by ring]
  exact hc

theorem Budget.zero (h : Budget V F A r) : F.f 0 0 ≤ exp (a*r) := by
  have he (k : Fin d) : dir V k 0 = 0 := by funext s;simp [dir]
  simpa [input,energy,he] using h 0

theorem Budget.power (h : Budget V F A r) (ha : 0 < a) (hp : 0 < b) :
    Budget V (F.raise ha hp) A r := by
  intro W
  refine (rpow_le_rpow (F.pos _ _).le (h W) hp.le).trans_eq ?_
  rw [←exp_mul]
  exact congrArg exp (by ring)

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Budget.layer
