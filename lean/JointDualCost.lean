import JointDualKernel
open Real Finset Matrix
open scoped MatrixOrder
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {δ t : ℝ}
  {A A' P : Matrix ι ι ℝ} {U U' B : ℕ → Matrix ι ι ℝ}

/-- Precision after k steps at the rates δ, 2δ, ... -/
def prec (δ : ℝ) (A : Matrix ι ι ℝ) (U : ℕ → Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  A+δ • ((k:ℝ) • U k - ∑ j ∈ range k, U j)

/-- Weight of the kth log determinant after summation by parts. -/
def coef (k : ℕ) : ℝ := 1/((k:ℝ)*(k+1))

/-- The logarithmic part of the comparison bound. -/
def logPart (l : ℕ) (δ : ℝ) (A : Matrix ι ι ℝ) (U : ℕ → Matrix ι ι ℝ) : ℝ :=
  Matrix.trace (A⁻¹*U 0) - δ⁻¹*log A.det + δ⁻¹*∑ k ∈ Ico 1 l, coef k*log (prec δ A U k).det

/-- δ times the missing covariance after step j, from the inverse precisions. -/
def tail (l : ℕ) (B : ℕ → Matrix ι ι ℝ) (j : ℕ) : Matrix ι ι ℝ :=
  (1/((j:ℝ)+1)) • B j - ∑ k ∈ Ico (j+1) l, coef k • B k

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem prec_zero (δ : ℝ) (A : Matrix ι ι ℝ) (U : ℕ → Matrix ι ι ℝ) :
    prec δ A U 0 = A := by simp [prec]

omit [Fintype ι] [DecidableEq ι] in
theorem prec_succ (δ : ℝ) (A : Matrix ι ι ℝ) (U : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    prec δ A U (k+1) = prec δ A U k+(δ*(k+1)) • (U (k+1)-U k) := by
  ext i j
  simp only [prec,sum_range_succ,Nat.cast_add,Nat.cast_one,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sub_apply,smul_eq_mul]
  ring

theorem coef_split {k : ℕ} (hk : 0 < k) : coef k = 1/(k:ℝ)-1/((k:ℝ)+1) := by
  have h : (k:ℝ) ≠ 0 := by positivity
  have h' : (k:ℝ)+1 ≠ 0 := by positivity
  unfold coef
  field_simp
  ring

theorem coef_nn (k : ℕ) : 0 ≤ coef k := by unfold coef; positivity

omit [Fintype ι] [DecidableEq ι] in
theorem tail_last (B : ℕ → Matrix ι ι ℝ) (hl : 0 < l) : tail l B (l-1) = (1/(l:ℝ)) • B (l-1) := by
  have he : ((l-1:ℕ):ℝ)+1 = l := by rw [Nat.cast_sub hl]; push_cast; ring
  rw [tail,he,Nat.sub_add_cancel hl,Ico_self,sum_empty,sub_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem tail_step (B : ℕ → Matrix ι ι ℝ) {j : ℕ} (hj : j+1 < l) :
    tail l B j-tail l B (j+1) = (1/((j:ℝ)+1)) • (B j-B (j+1)) := by
  have h := sum_eq_sum_Ico_succ_bot hj (fun k => coef k • B k)
  rw [tail,tail,h,coef_split (show 0 < j+1 by omega)]
  ext a b
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem prec_deriv {A : ℝ → Matrix ι ι ℝ} {U : ℝ → ℕ → Matrix ι ι ℝ}
    (hA : matDeriv A A' t) (hU : ∀ k, matDeriv (fun s => U s k) (U' k) t) (δ : ℝ) (k : ℕ) :
    matDeriv (fun s => prec δ (A s) (U s) k) (prec δ A' U' k) t := by
  intro i j
  simp only [prec,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.sum_apply,smul_eq_mul]
  exact (hA i j).fun_add ((((hU k i j).const_mul _).fun_sub
    (HasDerivAt.fun_sum fun b _ => hU b i j)).const_mul δ)

/-- Raw derivative of the logarithmic part along a differentiable curve. -/
theorem log_deriv {A : ℝ → Matrix ι ι ℝ} {U : ℝ → ℕ → Matrix ι ι ℝ}
    (hA : matDeriv A A' t) (hU : ∀ k, matDeriv (fun s => U s k) (U' k) t)
    (h : ∀ k < l, (prec δ (A t) (U t) k).det ≠ 0) (hl : 0 < l) :
    HasDerivAt (fun s => logPart l δ (A s) (U s))
      (Matrix.trace (-((A t)⁻¹*A'*(A t)⁻¹)*U t 0+(A t)⁻¹*U' 0)
        - δ⁻¹*Matrix.trace ((A t)⁻¹*A')
        + δ⁻¹*∑ k ∈ Ico 1 l, coef k*Matrix.trace ((prec δ (A t) (U t) k)⁻¹*prec δ A' U' k)) t := by
  have h₀ : (A t).det ≠ 0 := by simpa using h 0 hl
  have h₁ := ((hA.inv h₀).mul (hU 0)).trace
  have h₂ := (hA.logdet h₀).const_mul δ⁻¹
  have h₃ := (HasDerivAt.fun_sum (u := Ico 1 l) fun k hk =>
    ((prec_deriv hA hU δ k).logdet (h k (mem_Ico.mp hk).2)).const_mul (coef k)).const_mul δ⁻¹
  exact (h₁.fun_sub h₂).fun_add h₃

omit [DecidableEq ι] in
/-- Summation by parts of the derivative. -/
theorem regroup (B U' : ℕ → Matrix ι ι ℝ) (A' : Matrix ι ι ℝ) (hδ : δ ≠ 0) (hl : 0 < l) :
    Matrix.trace (B 0*U' 0) - δ⁻¹*Matrix.trace (B 0*A')
        + δ⁻¹*∑ k ∈ Ico 1 l, coef k*Matrix.trace (B k*prec δ A' U' k) =
      -(δ⁻¹*Matrix.trace (tail l B 0*A')) + ∑ j ∈ range l, Matrix.trace (tail l B j*U' j) := by
  have hc {k : ℕ} (hk : k ∈ Ico 1 l) : coef k*(k:ℝ) = 1/((k:ℝ)+1) := by
    have h : (k:ℝ) ≠ 0 := by have := (mem_Ico.mp hk).1; positivity
    unfold coef; field_simp
  have h₁ : ∑ k ∈ Ico 1 l, coef k*Matrix.trace (B k*prec δ A' U' k) =
      (∑ k ∈ Ico 1 l, coef k*Matrix.trace (B k*A')) +
      δ*((∑ k ∈ Ico 1 l, 1/((k:ℝ)+1)*Matrix.trace (B k*U' k)) -
        ∑ k ∈ Ico 1 l, ∑ j ∈ range k, coef k*Matrix.trace (B k*U' j)) := by
    rw [mul_sub,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [←hc hk,prec,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_sum,
      Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_sum,←mul_sum]
    simp only [smul_eq_mul]
    ring
  have h₂ : ∑ k ∈ Ico 1 l, ∑ j ∈ range k, coef k*Matrix.trace (B k*U' j) =
      ∑ j ∈ range l, ∑ k ∈ Ico (j+1) l, coef k*Matrix.trace (B k*U' j) :=
    sum_comm' fun k j => by simp only [mem_Ico,mem_range]; omega
  have h₃ (j : ℕ) (M : Matrix ι ι ℝ) : Matrix.trace (tail l B j*M) =
      1/((j:ℝ)+1)*Matrix.trace (B j*M) - ∑ k ∈ Ico (j+1) l, coef k*Matrix.trace (B k*M) := by
    rw [tail,Matrix.sub_mul,Matrix.smul_mul,Matrix.sum_mul,Matrix.trace_sub,Matrix.trace_smul,
      Matrix.trace_sum,smul_eq_mul]
    simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  have h₄ : ∑ j ∈ range l, 1/((j:ℝ)+1)*Matrix.trace (B j*U' j) =
      Matrix.trace (B 0*U' 0) + ∑ k ∈ Ico 1 l, 1/((k:ℝ)+1)*Matrix.trace (B k*U' k) := by
    rw [range_eq_Ico,sum_eq_sum_Ico_succ_bot hl]
    simp
  rw [h₁,h₂]
  simp only [h₃,sum_sub_distrib,h₄]
  simp only [Nat.cast_zero,zero_add,div_one,one_mul]
  field_simp
  ring

/-- The full comparison bound without the last log determinant, with
an additional scalar function of the time. -/
def total (l : ℕ) (δ : ℝ) (P A : Matrix ι ι ℝ) (U : ℕ → Matrix ι ι ℝ) : ℝ :=
  Matrix.trace (P*prec δ A U l)+logPart l δ A U

/-- Derivative of the bound, with one matrix coefficient for every variable. -/
theorem total_deriv {A : ℝ → Matrix ι ι ℝ} {U : ℝ → ℕ → Matrix ι ι ℝ}
    (hA : matDeriv A A' t) (hU : ∀ k, matDeriv (fun s => U s k) (U' k) t)
    (h : ∀ k < l, (prec δ (A t) (U t) k).det ≠ 0) (hl : 0 < l) (hδ : δ ≠ 0) (P : Matrix ι ι ℝ) :
    HasDerivAt (fun s => total l δ P (A s) (U s))
      (Matrix.trace ((P-(A t)⁻¹*U t 0*(A t)⁻¹
          -δ⁻¹ • tail l (fun k => (prec δ (A t) (U t) k)⁻¹) 0)*A')
        + δ*l*Matrix.trace (P*U' l)
        - δ*∑ j ∈ range l, Matrix.trace
          ((P-δ⁻¹ • tail l (fun k => (prec δ (A t) (U t) k)⁻¹) j)*U' j)) t := by
  have h₁ := ((prec_deriv hA hU δ l).const_mul P).trace
  have h₂ := log_deriv hA hU h hl
  refine (h₁.fun_add h₂).congr_deriv ?_
  have hr := regroup (fun k => (prec δ (A t) (U t) k)⁻¹) U' A' hδ hl
  simp only [prec_zero] at hr
  have h₃ : Matrix.trace (P*prec δ A' U' l) = Matrix.trace (P*A')+
      δ*(l*Matrix.trace (P*U' l)-∑ j ∈ range l, Matrix.trace (P*U' j)) := by
    rw [prec,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_sum,
      Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_sum]
    simp only [smul_eq_mul]
  have h₄ : Matrix.trace ((A t)⁻¹*A'*(A t)⁻¹*U t 0) = Matrix.trace ((A t)⁻¹*U t 0*(A t)⁻¹*A') := by
    rw [Matrix.mul_assoc ((A t)⁻¹*A'),Matrix.trace_mul_comm,←Matrix.mul_assoc]
  rw [h₃,Matrix.trace_add,Matrix.neg_mul,Matrix.trace_neg,h₄]
  simp only [Matrix.sub_mul,Matrix.trace_sub,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    sum_sub_distrib,mul_sub,←mul_sum]
  rw [←mul_assoc δ δ⁻¹,mul_inv_cancel₀ hδ,one_mul]
  linarith only [hr]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.total_deriv
