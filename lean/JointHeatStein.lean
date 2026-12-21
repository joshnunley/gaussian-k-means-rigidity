import JointHeatShift
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {q : Bool} {F : Flow κ a} {f : Field κ}

namespace Flow
variable (F : Flow κ a)

theorem zgrad_int (q : Bool) (y : κ → ℝ) (t : ℝ) (x : κ → ℝ) (i : κ) :
    Integrable (fun z => z*F.g i t (move q y t x z)) γ :=
  (Regular.normal.mul ((F.regG i).regular q y)).int (t,x)

theorem stein (q : Bool) (y : κ → ℝ) (t : ℝ) (x : κ → ℝ) (i : κ) :
    (∫ z, z*F.g i t (move q y t x z) ∂γ) =
      ∑ j, avg q y (F.H i j) t x * (amp q t * y j) := by
  let h := fun (j : κ) z => F.H i j t (move q y t x z)*(amp q t*y j)
  have hi (j : κ) (_ : j ∈ univ) : Integrable (h j) γ :=
    ((F.regH i j).moved q y t x).mul_const _
  have hd (z : ℝ) : HasDerivAt (fun r => F.g i t (move q y t x r)) (∑ j, h j z) z :=
    F.grad i t x (amp q t • y) z
  rw [normal_ibp hd ((F.regG i).moved q y t x) (integrable_finsetSum _ hi)
    (F.zgrad_int _ _ _ _ _),integral_finsetSum _ hi]
  simp only [h,integral_mul_const,avg]

def nextT (q : Bool) (y : κ → ℝ) : Field κ := fun t x =>
  avg q y F.T t x + speed t * (∑ i, ∑ j,
    (polarity q * y i * y j) * avg q y (F.H i j) t x)

def drift (q : Bool) (y u v : κ → ℝ) (i : κ) (t z : ℝ) :=
  vel u v t i + z*(changeAmp q t*y i)

omit [Fintype κ] in
theorem drift_regular (q : Bool) (y u v : κ → ℝ) (i : κ) :
    Regular (drift q y u v i) := by
  apply Regular.add (Regular.scalar (u := fun t => vel u v t i) (by unfold vel;fun_prop))
  exact Regular.normal.mul (Regular.scalar (u := fun t => changeAmp q t*y i) (by
    cases q <;> simp only [changeAmp,Bool.false_eq_true,↓reduceIte] <;> fun_prop))

theorem drift_cost (q : Bool) (y u v : κ → ℝ) (i : κ) (t : ℝ) (x : κ → ℝ) :
    (∫ z, F.g i t (move q y t x z)*drift q y u v i t z ∂γ) =
      avg q y (F.g i) t x * vel u v t i + speed t * (∑ j,
        (polarity q*y i*y j)*avg q y (F.H i j) t x) := by
  have he (z : ℝ) : F.g i t (move q y t x z)*drift q y u v i t z =
      F.g i t (move q y t x z)*vel u v t i +
        (z*F.g i t (move q y t x z))*(changeAmp q t*y i) := by unfold drift;ring
  simp_rw [he]
  rw [integral_add (((F.regG i).moved q y t x).mul_const _)
    ((F.zgrad_int q y t x i).mul_const _),integral_mul_const,integral_mul_const,F.stein,
    sum_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc (speed t),← mul_assoc (speed t),← mul_assoc (speed t),←amp_prod]
  ring

end Flow
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.drift_cost
