import JointDetProduct
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Filter Topology
variable {f : ℝ → Matrix ι ι ℝ} {t : ℝ}

namespace matDeriv

omit [DecidableEq ι] in
theorem const_mul (hf : matDeriv f A t) (B : Matrix ι ι ℝ) :
    matDeriv (fun s => B*f s) (B*A) t := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hf k j).const_mul _

theorem det (hf : matDeriv f A t) (h : (f t).det ≠ 0) :
    HasDerivAt (fun s => (f s).det)
      ((f t).det * Matrix.trace ((f t)⁻¹ * A)) t := by
  have he := (hf.const_mul (f t)⁻¹).det_identity
    (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h))
  have hm (s : ℝ) :
      (f t).det * ((f t)⁻¹*f s).det = (f s).det := by
    rw [←Matrix.det_mul,←Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mul]
  have hd := he.const_mul (f t).det
  simp_rw [hm] at hd
  exact hd

theorem logdet (hf : matDeriv f A t) (h : (f t).det ≠ 0) :
    HasDerivAt (fun s => log (f s).det) (Matrix.trace ((f t)⁻¹*A)) t := by
  have hd := (hf.det h).log h
  rwa [mul_div_cancel_left₀ _ h] at hd

omit [Fintype ι] [DecidableEq ι] in
theorem line (A B : Matrix ι ι ℝ) (t : ℝ) :
    matDeriv (fun s : ℝ => A+s • B) B t := by
  intro i j
  simpa using (((hasDerivAt_id' t).mul_const (B i j)).const_add (A i j))

end matDeriv

theorem logdet_limit (hA : A.PosDef) (B : Matrix ι ι ℝ) :
    Tendsto (fun t : ℝ => (log (A+t • B).det-log A.det)/t)
      (𝓝[>] 0) (𝓝 (Matrix.trace (A⁻¹*B))) := by
  have hd := (matDeriv.line A B 0).logdet (by simpa using hA.det_pos.ne')
  have ht := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  simpa only [zero_add,zero_smul,add_zero,smul_eq_mul,inv_mul_eq_div] using ht

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.logdet_limit
