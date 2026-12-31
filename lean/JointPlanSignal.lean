import JointStackShift
import AccessAttain
/-! A finite plan keeps the correlation of a displacement with the final signs. -/
open MeasureTheory ProbabilityTheory Real Matrix
noncomputable section
namespace Lloyd.Joint
open Access (inputs Input Schedule Delayed Plan Narrow Datum datum frame_exists)

/-- Correlation of the computed row functions of a plan with the sign of a projection. -/
def planSignal {r m w : ℕ} (p : Plan r m w) (q : Fin r → ℝ) (x : Datum ((m+1)*w)) : ℝ :=
  (∑ k : Fin ((m+1)*w), (p.c k ⬝ᵥ q)*p.φ k x)*phase (∑ k : Fin ((m+1)*w), (p.c k ⬝ᵥ q)*x.2 k)

theorem young {x η : ℝ} (hη : 0 < η) : |x| ≤ (x^2/η+η)/2 := by
  have h : 0 ≤ (|x|-η)^2/η := by positivity
  have he : (|x|-η)^2/η = x^2/η+η-2*|x| := by
    rw [←sq_abs x]
    field_simp
    ring
  linarith

theorem plan_signal {ι : Type} [Fintype ι] {r m : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {D : Input r (m+1) → Fin r → ℝ} (hS : Schedule (m+1) S)
    (hD : Delayed (m+1) S (1-S 1) D) (q : ι → Fin r → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : ℕ) (p : Plan r m w), 0 < w ∧ Nonempty (Narrow p) ∧ ∀ i,
      ∫ z, (q i ⬝ᵥ D z)*phase (∑ j, z.2 j ⬝ᵥ q i) ∂(inputs (m+1) S) - ε ≤
        ∫ x, planSignal p (q i) x ∂(datum ((m+1)*w)) := by
  obtain ⟨w,hr,F,hF⟩ := frame_exists hS hD
  set N := (m+1)*w with hN
  set C : ℝ := ∑ i, ∑ k : Fin N, |F.coeff k ⬝ᵥ q i| with hC
  have hC₀ : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  set η := ε/(C+1) with hη
  have hη₀ : 0 < η := by positivity
  obtain ⟨G,h1,h2,h3,h4,h5,h6⟩ := F.smooth hη₀
  refine ⟨w,F.plan hS h1 h2 h3 h4 h5,F.width,⟨F.narrow hS h1 h2 h3 h4 h5 hr⟩,fun i => ?_⟩
  set μ := inputs (m+1) S with hμ
  let t : Fin N → ℝ := fun k => F.coeff k ⬝ᵥ q i
  let s : Input r (m+1) → ℝ := fun z => phase (∑ j, z.2 j ⬝ᵥ q i)
  have hs : Measurable s := phase_measurable.comp (by unfold dotProduct;fun_prop)
  have hsb (z : Input r (m+1)) : |s z| = 1 := abs_phase _
  have hGm (k : ℕ) : Measurable (G k) := (h1 k).cont.continuous.measurable
  have hG : MemLp (fun z => ∑ k : Fin N, t k*G k z) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ => ((h1 k).memLp μ).const_mul _
  have hP : MemLp (fun z => ∑ k : Fin N, t k*F.ψ k z) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ => (F.mem k).const_mul _
  have hint {f : Input r (m+1) → ℝ} (hf : MemLp f 2 μ) : Integrable (fun z => f z*s z) μ := by
    refine (hf.integrable (by norm_num)).mul_bdd (c := 1) hs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,hsb]
  have e₁ : ∫ x, planSignal (F.plan hS h1 h2 h3 h4 h5) (q i) x ∂(datum N) =
      ∫ z, (∑ k : Fin N, t k*G k z)*s z ∂μ := by
    have hm : Measurable (fun z => (∑ k : Fin N, t k*G k z)*s z) :=
      (Finset.measurable_sum Finset.univ fun (k : Fin N) _ => (hGm k).const_mul (t k)).mul hs
    rw [←F.integral_build hS hm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hc (k : Fin N) : (F.plan hS h1 h2 h3 h4 h5).c k = F.coeff k := if_pos k.2
    have hl : ∑ j, (F.build x).2 j ⬝ᵥ q i = ∑ k : Fin N, (F.coeff k ⬝ᵥ q i)*x.2 k := by
      rw [←sum_dotProduct,F.sum_build,sum_dotProduct]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_dotProduct,smul_eq_mul,mul_comm]
    simp only [planSignal,s,hl]
    simp_rw [hc]
    rfl
  have e₂ : ∫ z, (q i ⬝ᵥ D z)*s z ∂μ = ∫ z, (∑ k : Fin N, t k*F.ψ k z)*s z ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hF] with z hz
    rw [hz,dotProduct_sum,Finset.sum_range]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by
      rw [dotProduct_smul,smul_eq_mul,mul_comm,dotProduct_comm]
  rw [e₁]
  change ∫ z, (q i ⬝ᵥ D z)*s z ∂μ - ε ≤ _
  rw [e₂,sub_le_comm,←integral_sub (hint hP) (hint hG)]
  have hsq (k : Fin N) : Integrable (fun z => (G k z-F.ψ k z)^2) μ :=
    (((h1 k).memLp μ).sub (F.mem k)).integrable_sq
  have hb (k : Fin N) : Integrable (fun z => |t k| * (((G k z-F.ψ k z)^2/η+η)/2)) μ :=
    ((((hsq k).div_const η).add (integrable_const η)).div_const 2).const_mul _
  calc ∫ z, (∑ k : Fin N, t k*F.ψ k z)*s z - (∑ k : Fin N, t k*G k z)*s z ∂μ ≤
      ∫ z, ∑ k : Fin N, |t k| * (((G k z-F.ψ k z)^2/η+η)/2) ∂μ := by
        refine integral_mono ((hint hP).sub (hint hG)) (integrable_finsetSum _ fun k _ => hb k)
          fun z => ?_
        have he : (∑ k : Fin N, t k*F.ψ k z)*s z - (∑ k : Fin N, t k*G k z)*s z =
            ∑ k : Fin N, t k*(F.ψ k z-G k z)*s z := by
          rw [←sub_mul,←Finset.sum_sub_distrib,Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        change (∑ k : Fin N, t k*F.ψ k z)*s z - (∑ k : Fin N, t k*G k z)*s z ≤ _
        rw [he]
        refine Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_
        rw [abs_mul,abs_mul,hsb,mul_one,abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (young hη₀) (abs_nonneg _)
    _ = ∑ k : Fin N, |t k| * ((∫ z, (G k z-F.ψ k z)^2 ∂μ)/η+η)/2 := by
        rw [integral_finsetSum _ fun k _ => hb k]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul,integral_div,integral_add ((hsq k).div_const η) (integrable_const η),
          integral_div,integral_const,probReal_univ,one_smul]
        ring
    _ ≤ ∑ k : Fin N, |t k| * η := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := h6 k k.2
        have h' : (∫ z, (G k z-F.ψ k z)^2 ∂μ)/η ≤ η := by
          rw [div_le_iff₀ hη₀,←sq];exact h
        have := mul_le_mul_of_nonneg_left h' (abs_nonneg (t k))
        linarith
    _ = (∑ k : Fin N, |t k|)*η := (Finset.sum_mul _ _ _).symm
    _ ≤ (C+1)*η := by
        refine mul_le_mul_of_nonneg_right ?_ hη₀.le
        have h := Finset.single_le_sum (f := fun i => ∑ k : Fin N, |F.coeff k ⬝ᵥ q i|)
          (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ i)
        exact h.trans (by linarith)
    _ = ε := by rw [hη];field_simp

end Lloyd.Joint
#print axioms Lloyd.Joint.plan_signal
