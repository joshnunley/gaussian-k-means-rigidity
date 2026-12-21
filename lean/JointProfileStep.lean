import JointRowPotential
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

variable {M : Profile ι d}

theorem cap_split (a : ℝ) (M : Profile ι d) (W : Rows ι d) (k : Fin d)
    (A : Matrix ι ι ℝ) (y : ι → ℝ) :
    (∑ i, potential a (Function.update M k A i) (Function.update W k y i)) =
      (∑ i ∈ univ.erase k, potential a (M i) (W i)) + potential a A y := by
  rw [←sum_erase_add _ _ (mem_univ k),Function.update_self,Function.update_self]
  refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
  simp [(mem_erase.mp hi).1]

theorem Cap.change_row (h : Cap V F M r) (ha : 0 < a) (k : Fin d)
    (hA : A.PosDef) (hb : M k = A+a • vecMulVec y y) :
    Cap V (F.step false (dir V k y)) (Function.update M k A) r := by
  intro W
  have hi := F.reg.moved false (dir V k y) 0 (input V W)
  let L := ∑ i ∈ univ.erase k, potential a (M i) (W i)
  have hb' : (M k).PosDef := hb.symm ▸ pos_step hA ha.le y
  have he (z : ℝ) : F.f 0 (Heat.move false (dir V k y) 0 (input V W) z) ≤
      exp (a*(r+L+potential a (M k) (W k+z • y))) := by
    have hz := h (Function.update W k (W k+z • y))
    rw [input_update] at hz
    have hs := cap_split a M W k (M k) (W k+z • y)
    rw [Function.update_eq_self] at hs
    rw [hs,←add_assoc] at hz
    simpa only [Heat.move,Heat.amp,Bool.false_eq_true,↓reduceIte,cos_zero,one_smul] using hz
  have hs := cap_split a M W k A (W k)
  rw [Function.update_eq_self] at hs
  rw [hs,←add_assoc]
  exact integrate_potential ha hA hb' hb hi he

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Cap.change_row
