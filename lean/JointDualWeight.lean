import JointDualUniform
import JointFiniteTrial
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ} {δ β a M e c η K ε : ℝ} {w z v : ι → ℝ}
  {A D P R X Z : Matrix ι ι ℝ} {S : ℕ → Matrix ι ι ℝ}

theorem abel_last (f : ℕ → ℝ) (p : ℝ) (n : ℕ) : ∑ j ∈ range (n+1), (p-f j) =
    ∑ k ∈ range n, ((k:ℝ)+1)*(f (k+1)-f k)+((n:ℝ)+1)*(p-f n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    push_cast; ring

theorem abel_swap (u b : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, u (k+1)*(b k-b (k+1))+u (n+1)*b n =
      u 0*b 0+∑ k ∈ range n, (u (k+1)-u k)*b k+(u (n+1)-u n)*b n := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have := ih
    rw [sum_range_succ,sum_range_succ]
    linear_combination this

local notation "𝐔" => cur w S
local notation "𝐃" => prec δ A (cur w S)
local notation "𝐑" => reach (n+1) δ P A (cur w S)

/-- Coordinates of the derivative of the bound in the weights. -/
def rate (n : ℕ) (δ : ℝ) (P : Matrix ι ι ℝ) (w : ι → ℝ) (R : ℕ → Matrix ι ι ℝ) (i : ι) : ℝ :=
  δ*∑ j ∈ range (n+1), ∑ b, w b*(chi (P i b)-chi (R j i b))

omit [Fintype ι] [DecidableEq ι] in
theorem curD_herm (h : R.IsHermitian) (w v : ι → ℝ) : (curD w v R 0).IsHermitian := by
  ext i j
  simp only [curD,Matrix.of_apply,conjTranspose_apply,star_trivial,Matrix.zero_apply,matSym h j i]
  ring

omit [DecidableEq ι] in
theorem weight_term (hR : R.IsHermitian) (w v : ι → ℝ) :
    Matrix.trace (R*curD w v (Kmat R) 0)-psumD w v (Kmat R) 0 =
      ∑ i, ∑ j, (v i*w j+w i*v j)*chi (R i j) := by
  have hK : (Kmat R).IsHermitian := by
    ext i j
    simp only [Kmat,Matrix.of_apply,conjTranspose_apply,star_trivial,matSym hR j i]
  rw [←pair_trace _ (curD_herm hK w v)]
  simp only [Trial.pairing,psumD,curD,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [psi_K]
  simp only [Kmat,Matrix.of_apply,Matrix.zero_apply,mul_zero,add_zero]
  ring

omit [DecidableEq ι] in
theorem cross_sum {T : Matrix ι ι ℝ} (hT : ∀ i j, T i j = T j i) (w v : ι → ℝ) :
    ∑ i, ∑ j, (v i*w j+w i*v j)*T i j = 2*∑ i, v i*∑ j, w j*T i j := by
  have h₁ : ∑ i, ∑ j, w i*v j*T i j = ∑ i, ∑ j, v i*w j*T i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hT j i]; ring
  have h₂ : ∑ i, v i*∑ j, w j*T i j = ∑ i, ∑ j, v i*w j*T i j :=
    sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  simp only [add_mul,sum_add_distrib,h₁]
  rw [h₂,two_mul]

/-- The variational inequality in the weights. -/
theorem Best.weights (h : Best (simplex ι a) (n+1) δ P z w A S) (hδ : 0 < δ) (hP : P.PosDef)
    (hu : ∀ i, P i i = 1) (ha : 0 < a) (hv : v ∈ simplex ι a) :
    0 ≤ ∑ i, (rate n δ P w 𝐑 i-z i)*(v i-w i) := by
  have hw : ∀ i, 0 < w i := fun i => ha.trans_le (h.mem.1 i)
  let x := fun i => v i-w i
  have hline (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) : (fun i => w i+s*x i) ∈ simplex ι a := by
    refine ⟨fun i => ?_,?_⟩
    · have h₁ := mul_nonneg hs.1.le (sub_nonneg.mpr (hv.1 i))
      have h₂ := mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr (h.mem.1 i))
      simp only [x]; nlinarith
    · simp only [x,sum_add_distrib,←mul_sum,sum_sub_distrib,h.mem.2,hv.2]; ring
  have hd := value_deriv (δ := δ) (l := n+1) (t := 0) (w := fun s i => w i+s*x i) (A := fun _ => A)
    (S := fun _ => S) (w' := x) (A' := 0) (S' := fun _ => 0)
    (fun i => by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (x i)).const_add (w i))
    (matDeriv_const A 0) (fun k => matDeriv_const (S k) 0)
    (fun k hk => by simp only [zero_mul,add_zero]; exact (h.feas.prec_pos hδ.le w hk.le).det_pos.ne')
    (Nat.succ_pos n) hδ.ne' P
  simp only [zero_mul,add_zero,mul_zero,trace_zero,zero_add] at hd
  have hz : HasDerivAt (fun s : ℝ => 2*∑ i, (w i+s*x i)*z i) (2*∑ i, x i*z i) 0 := by
    refine (HasDerivAt.fun_sum fun i _ => ?_).const_mul 2
    have : HasDerivAt (fun s : ℝ => w i+s*x i) (x i) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (x i)).const_add (w i)
    exact this.mul_const (z i)
  have hs := slope_nn (hd.fun_sub hz) (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    simp only [zero_mul,add_zero]
    exact h.least _ (hline s hs) A S h.feas)
  have e₁ := weight_term hP.isHermitian w x
  rw [←h.feas.last] at e₁
  have e₂ (j : ℕ) (hj : j ∈ range (n+1)) :
      Matrix.trace (𝐑 j*curD w x (S j) 0)-psumD w x (S j) 0 =
        ∑ i, ∑ b, (x i*w b+w i*x b)*chi (𝐑 j i b) := by
    have hj := mem_range.mp hj
    have := weight_term (h.feas.reach_herm hδ hP.isHermitian w hj) w x
    rwa [←h.path_eq hδ hP hu hw hj] at this
  rw [e₁,sum_congr rfl e₂] at hs
  have e₃ : δ*((n+1:ℕ):ℝ)*(∑ i, ∑ j, (x i*w j+w i*x j)*chi (P i j)) -
      δ*∑ j ∈ range (n+1), ∑ i, ∑ b, (x i*w b+w i*x b)*chi (𝐑 j i b) =
        2*∑ i, x i*rate n δ P w 𝐑 i := by
    have e₄ (j : ℕ) (hj : j ∈ range (n+1)) :
        ∑ i, ∑ b, (x i*w b+w i*x b)*(chi (P i b)-chi (𝐑 j i b)) =
          2*∑ i, x i*∑ b, w b*(chi (P i b)-chi (𝐑 j i b)) := by
      refine cross_sum (T := fun i b => chi (P i b)-chi (𝐑 j i b)) (fun i b => ?_) w x
      rw [matSym hP.isHermitian i b,
        matSym (h.feas.reach_herm hδ hP.isHermitian w (mem_range.mp hj)) i b]
    have e₅ : ∑ j ∈ range (n+1), ∑ i, ∑ b, (x i*w b+w i*x b)*(chi (P i b)-chi (𝐑 j i b)) =
        ((n+1:ℕ):ℝ)*(∑ i, ∑ j, (x i*w j+w i*x j)*chi (P i j)) -
          ∑ j ∈ range (n+1), ∑ i, ∑ b, (x i*w b+w i*x b)*chi (𝐑 j i b) := by
      simp only [mul_sub,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [mul_assoc,←mul_sub,←e₅,sum_congr rfl e₄,←mul_sum,sum_comm]
    simp only [rate,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring
  rw [e₃] at hs
  have e₆ : ∑ i, (rate n δ P w 𝐑 i-z i)*(v i-w i) =
      ∑ i, x i*rate n δ P w 𝐑 i-∑ i, x i*z i := by
    rw [←sum_sub_distrib]; exact sum_congr rfl fun i _ => by simp only [x]; ring
  rw [e₆]
  linarith only [hs]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Best.weights
