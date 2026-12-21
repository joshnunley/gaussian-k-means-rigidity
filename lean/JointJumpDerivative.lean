import JointJumpLine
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


def residualLine (B X : Matrix ι ι ℝ) (a t : ℝ) :=
  t • (B⁻¹*X*(segment B X a t)⁻¹)

theorem residual_deriv (hb : B.PosDef) (hx : (segment B X a t).PosDef) :
    matDeriv (residualLine B X a)
        ((segment B X a t)⁻¹*X*(segment B X a t)⁻¹) t := by
  have h := ((segment_deriv hx).const_mul (B⁻¹*X)).smul (hasDerivAt_id' t)
  have he := congrArg (fun M : Matrix ι ι ℝ => M*X*(segment B X a t)⁻¹)
    (segment_solution hb hx)
  simp only [Matrix.mul_assoc,Matrix.add_mul,Matrix.smul_mul] at he
  simp only [Matrix.mul_assoc,one_smul,Matrix.mul_smul] at h
  rw [he] at h
  change matDeriv (fun s => s • (B⁻¹*X*(segment B X a s)⁻¹)) _ _
  simpa only [Matrix.mul_assoc] using h

def gap (w : ι → ℝ) (P B X : Matrix ι ι ℝ) (a t : ℝ) :=
  pairing X (residualLine B X a t - G w (P+t • X))

def gapSlope (w : ι → ℝ) (P B X : Matrix ι ι ℝ) (a t : ℝ) :=
  quadratic (segment B X a t)⁻¹ X - pairing X (tangent w (P+t • X) X)

theorem gap_deriv (hb : B.PosDef) (hx : (segment B X a t).PosDef)
    (hs : X.IsHermitian) (hp : Inside (P+t • X)) (w : ι → ℝ) :
    HasDerivAt (gap w P B X a) (gapSlope w P B X a t) t := by
  have h := ((residual_deriv hb hx).sub ((matDeriv.line P X t).gradient hp w)).pair X
  have he (A T : Matrix ι ι ℝ) : pairing X (A-T) = pairing X A - pairing X T := by
    simp [Trial.pairing,mul_sub,sum_sub_distrib]
  have hm : ((segment B X a t)⁻¹*X*(segment B X a t)⁻¹).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,hx.inv.isHermitian.eq,hs.eq,
        Matrix.mul_assoc]
  rw [he _ _,pair_trace X hm,←Matrix.mul_assoc X,←Matrix.mul_assoc X] at h
  exact h

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.gap_deriv
