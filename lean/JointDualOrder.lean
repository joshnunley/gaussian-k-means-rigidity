import JointDualCost
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
open Real Finset Matrix Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B X Y Z H : Matrix ι ι ℝ} {t c : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem nonneg_psd : 0 ≤ A ↔ A.PosSemidef := Matrix.nonneg_iff_posSemidef

omit [Fintype ι] [DecidableEq ι] in
theorem PosDef_mono (hA : A.PosDef) (h : A ≤ B) : B.PosDef := by
  simpa using hA.add_posSemidef (nonneg_psd.mp (sub_nonneg.mpr h))

omit [Fintype ι] [DecidableEq ι] in
theorem herm_of_le (hA : A.IsHermitian) (h : A ≤ B) : B.IsHermitian := by
  simpa using hA.add (nonneg_psd.mp (sub_nonneg.mpr h)).isHermitian

omit [DecidableEq ι] in
theorem trace_mono (hA : 0 ≤ A) (h : X ≤ Y) : Matrix.trace (A*X) ≤ Matrix.trace (A*Y) := by
  have := trace_prod_nn (nonneg_psd.mp hA) (nonneg_psd.mp (sub_nonneg.mpr h))
  rwa [Matrix.mul_sub,Matrix.trace_sub,sub_nonneg] at this

omit [DecidableEq ι] in
theorem trace_mono_left (hA : 0 ≤ A) (h : X ≤ Y) : Matrix.trace (X*A) ≤ Matrix.trace (Y*A) := by
  rw [Matrix.trace_mul_comm X,Matrix.trace_mul_comm Y]
  exact trace_mono hA h

theorem PosDef.unit (h : A.PosDef) : IsUnit A.det := isUnit_iff_ne_zero.mpr h.det_pos.ne'

/-- Two forms of the difference of inverses. -/
theorem inv_sub (hA : A.PosDef) (hB : B.PosDef) : A⁻¹-B⁻¹ = A⁻¹*(B-A)*B⁻¹ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,nonsing_inv_mul _ (PosDef.unit hA),one_mul,Matrix.mul_assoc,
    mul_nonsing_inv _ (PosDef.unit hB),mul_one]

theorem inv_anti (hA : A.PosDef) (h : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have hB := PosDef_mono hA h
  have hE := nonneg_psd.mp (sub_nonneg.mpr h)
  have h₁ := inv_sub hA hB
  have h₂ : A⁻¹ = B⁻¹+B⁻¹*(B-A)*A⁻¹ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,nonsing_inv_mul _ (PosDef.unit hB),one_mul,Matrix.mul_assoc,
      mul_nonsing_inv _ (PosDef.unit hA),mul_one]
    abel
  have h₃ : A⁻¹-B⁻¹ = B⁻¹*(B-A)*B⁻¹+B⁻¹*((B-A)*A⁻¹*(B-A))*B⁻¹ := by
    rw [h₁]
    nth_rw 1 [h₂]
    simp only [Matrix.add_mul,Matrix.mul_assoc]
  rw [←sub_nonneg,h₃]
  have hb := hB.inv.isHermitian
  exact add_nonneg (nonneg_psd.mpr (sandwich hE hb))
    (nonneg_psd.mpr (sandwich (sandwich hA.inv.posSemidef hE.isHermitian) hb))

omit [Fintype ι] [DecidableEq ι] in
theorem line_pos (hA : A.PosDef) (h : A ≤ B) (ht : 0 ≤ t) : (A+t • (B-A)).PosDef :=
  hA.add_posSemidef ((nonneg_psd.mp (sub_nonneg.mpr h)).smul ht)

/-- Upper and lower bounds for the increase of the log determinant. -/
theorem logdet_bounds (hA : A.PosDef) (h : A ≤ B) :
    Matrix.trace (B⁻¹*(B-A)) ≤ log B.det-log A.det ∧
      log B.det-log A.det ≤ Matrix.trace (A⁻¹*(B-A)) := by
  have hE := sub_nonneg.mpr h
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s : ℝ => log (A+s • (B-A)).det)
      (Matrix.trace ((A+t • (B-A))⁻¹*(B-A))) t :=
    (matDeriv.line A (B-A) t).logdet (line_pos hA h ht).det_pos.ne'
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => log (A+s • (B-A)).det)
    (fun t => Matrix.trace ((A+t • (B-A))⁻¹*(B-A))) zero_lt_one
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt) (fun s hs => hd s hs.1.le)
  have hs : A+(1:ℝ) • (B-A) = B := by simp
  rw [hs,zero_smul,add_zero,sub_zero,div_one] at he
  rw [←he]
  constructor
  · refine trace_mono_left hE (inv_anti (line_pos hA h hc.1.le) ?_)
    exact (add_le_add le_rfl (smul_le_smul_of_nonneg_right hc.2.le hE)).trans_eq hs
  · exact trace_mono_left hE (inv_anti hA (le_add_of_nonneg_right (smul_nonneg hc.1.le hE)))

theorem logdet_mono (hA : A.PosDef) (h : A ≤ B) : log A.det ≤ log B.det := by
  have hB := PosDef_mono hA h
  have := trace_mono (nonneg_psd.mpr hB.inv.posSemidef) (sub_nonneg.mpr h)
  rw [mul_zero,trace_zero] at this
  linarith only [this,(logdet_bounds hA h).1]

theorem floor (h : A.PosDef) : ∃ c : ℝ, 0 < c ∧ c • (1 : Matrix ι ι ℝ) ≤ A := by
  rcases isEmpty_or_nonempty ι with hi|hi
  · exact ⟨1,one_pos,le_of_eq (Subsingleton.elim _ _)⟩
  have hs := h.isStrictlyPositive
  obtain ⟨r,hr,hl⟩ := (CFC.exists_pos_algebraMap_le_iff hs.isSelfAdjoint).2 fun x hx => hs.spectrum_pos hx
  exact ⟨r,hr,by rwa [Algebra.algebraMap_eq_smul_one] at hl⟩

/-- Positive definiteness persists for a small symmetric perturbation. -/
theorem pos_near (h : A.PosDef) (hH : H.IsHermitian) :
    ∀ᶠ s : ℝ in 𝓝 0, (A+s • H).PosDef := by
  obtain ⟨c,hc,hl⟩ := floor h
  let L := ‖H‖+1
  have hL : 0 < L := by positivity
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (div_pos hc hL)) (div_pos hc hL)] with s hs
  have hcap (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (hn : ‖M‖ = ‖H‖) : M ≤ ‖H‖ • 1 := hn ▸ op_cap hM
  have h₁ : -(|s| • ‖H‖ • (1:Matrix ι ι ℝ)) ≤ s • H := by
    rcases le_total 0 s with h0|h0
    · rw [abs_of_nonneg h0,←smul_neg]
      exact smul_le_smul_of_nonneg_left (neg_le.mp (hcap _ hH.neg (norm_neg H))) h0
    · rw [abs_of_nonpos h0,neg_smul,neg_neg]
      exact smul_le_smul_of_nonpos_left (hcap _ hH rfl) h0
  have h₂ : |s| * ‖H‖ < c := by
    have := mul_lt_mul_of_pos_right (abs_lt.mpr hs) hL
    rw [div_mul_cancel₀ _ hL.ne'] at this
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)) this
    unfold L; linarith
  refine PosDef_mono (PosDef.one.smul (sub_pos.mpr h₂)) ?_
  rw [sub_smul,sub_eq_add_neg,←smul_smul]
  exact add_le_add hl h₁

omit [DecidableEq ι] in
theorem entry_trace (h : A.PosSemidef) (i j : ι) : |A i j| ≤ Matrix.trace A := by
  have h₁ := (matPSD h).entries (matSym h.isHermitian) i j
  have hd (k : ι) : 0 ≤ A k k := (matPSD h).diagonal k
  have hk (k : ι) : A k k ≤ Matrix.trace A :=
    single_le_sum (f := fun k => A k k) (fun k _ => hd k) (mem_univ k)
  have ht := (hd i).trans (hk i)
  have h₂ := h₁.trans (mul_le_mul (hk i) (hk j) (hd j) ht)
  rw [←sq] at h₂
  exact abs_le_of_sq_le_sq h₂ ht

omit [DecidableEq ι] in
theorem quadratic_mono (hZ : Z.IsHermitian) (hA : 0 ≤ A) (h : A ≤ B) :
    quadratic A Z ≤ quadratic B Z := by
  have hB := hA.trans h
  have h₁ := trace_mono (nonneg_psd.mpr (sandwich (nonneg_psd.mp hA) hZ)) h
  have h₂ := trace_mono_left (nonneg_psd.mpr (sandwich (nonneg_psd.mp hB) hZ)) h
  have e₁ : Matrix.trace (Z*A*Z*B) = Matrix.trace (A*(Z*B*Z)) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e₂ : Matrix.trace (B*(Z*B*Z)) = quadratic B Z := by
    rw [quadratic,Matrix.trace_mul_comm]
  rw [quadratic,←e₂]
  exact (h₁.trans_eq e₁).trans h₂

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.logdet_bounds
#print axioms Lloyd.Joint.Trial.Quad.pos_near
