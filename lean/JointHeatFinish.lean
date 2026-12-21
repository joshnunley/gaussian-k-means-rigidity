import JointHeatCommon
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {q : Bool} {F : Flow κ a} {f : Field κ}
open scoped ENNReal RealInnerProductSpace
variable {D : κ → κ → ℝ} {c : ℝ} {n : ℕ}
namespace Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Test.finish (h : F.Test D c) (u : κ → E)
    (hu : ∀ i j, ⟪u i,u j⟫ = D i j) :
    (∫⁻ z, F.eval (fun i => ⟪u i,z⟫) ∂stdGaussian E) ≤
      ENNReal.ofReal (exp (a*c/2)*F.f 0 0) := by
  let e := stdOrthonormalBasis ℝ E
  let Y := fun k i => ⟪u i,e k⟫
  have he : (fun i j => D i j - ∑ k, Y k i * Y k j) = 0 := by
    funext i j
    erw [←hu,←e.sum_inner_mul_inner,Pi.zero_apply,Pi.zero_apply,sub_eq_zero]
    exact sum_congr rfl fun k _ => congrArg (⟪u i, e k⟫ * ·) (real_inner_comm _ _)
  obtain ⟨G,hG,hz,hg⟩ := h.common Y
  rw [he] at hG
  have hG' := ENNReal.ofReal_le_ofReal (hG.endpoints 0)
  rw [←hz]
  refine le_trans (le_of_eq ?_) hG'
  change _ = G.eval 0
  rw [hg,stdGaussian_eq_map_pi_orthonormalBasis e,
    lintegral_map (show Measurable (fun z : E => F.eval (fun i => ⟪u i,z⟫)) from F.eval_meas.comp (by fun_prop)) (by fun_prop)]
  simp only [zero_add]
  refine lintegral_congr fun z => congrArg F.eval ?_
  funext i
  simp [offset,Y,inner_sum,real_inner_smul_right]

theorem Test.moment {β : ℝ} {d : ℕ} (h : F.Test D c)
    (u : κ → EuclideanSpace ℝ κ) (hu : ∀ i j, (d:ℝ)*⟪u i,u j⟫ = D i j)
    (hf : ∀ x, F.f (π/2) x = fraction p (β • x)) :
    gaussianMoment d u p β ≤ ENNReal.ofReal (exp (a*c/2)*F.f 0 0) := by
  have he (i j : κ) : ⟪√(d:ℝ) • u i,√(d:ℝ) • u j⟫ = D i j := by
    rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq,sq_sqrt (by positivity),hu]
  refine le_trans (le_of_eq ?_) (h.finish (fun i => √(d:ℝ) • u i) he)
  unfold gaussianMoment
  refine lintegral_congr fun z => ?_
  simp only [eval,hf,fracNN,real_inner_smul_left]
  congr 2
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

end Flow
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.Test.moment
