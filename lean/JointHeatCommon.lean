import JointHeatEndpoints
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

def offset (Y : Fin n → κ → ℝ) (z : Fin n → ℝ) := ∑ i, z i • Y i

omit [Fintype κ] in
theorem common_split (Y : Fin (n+1) → κ → ℝ) (G : (κ → ℝ) → ℝ≥0∞)
    (hg : Measurable G) :
    (∫⁻ z, G (offset Y z) ∂copies γ (n+1)) =
      ∫⁻ r, ∫⁻ z, G (r • Y 0 + offset (fun i => Y i.succ) z) ∂copies γ n ∂γ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => γ) 0).symm
  have hm : Measurable (fun w : ℝ × (Fin n → ℝ) =>
      G (w.1 • Y 0 + offset (fun i => Y i.succ) w.2)) :=
    hg.comp (by unfold offset;fun_prop)
  rw [←lintegral_prod _ hm.aemeasurable]
  unfold copies
  rw [←h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp only [offset,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.sum_univ_succ,Fin.insertNth_zero,Fin.zero_succAbove,Fin.cons_zero,Fin.cons_succ,
    Equiv.coe_fn_mk,cast_eq]

def eval (F : Flow κ a) (x : κ → ℝ) := ENNReal.ofReal (F.f (π/2) x)

theorem eval_meas (F : Flow κ a) : Measurable F.eval :=
  (F.cf.comp (show Continuous (fun x : κ → ℝ => (π/2,x)) by fun_prop)).measurable.ennreal_ofReal

theorem eval_step (F : Flow κ a) (y x : κ → ℝ) :
    (F.step true y).eval x = ∫⁻ z, F.eval (x+z • y) ∂γ := by
  unfold eval
  change ENNReal.ofReal (avg true y F.f (π/2) x) = _
  rw [avg,ofReal_integral_eq_lintegral_ofReal (F.reg.moved _ _ _ _)
    (Eventually.of_forall fun _ => (F.pos _ _).le)]
  simp only [move,amp,↓reduceIte,sin_pi_div_two,one_smul]

theorem Test.common (h : F.Test D c) (Y : Fin n → κ → ℝ) :
    ∃ G : Flow κ a, G.Test (fun i j => D i j - ∑ k, Y k i * Y k j) c ∧
      G.f 0 = F.f 0 ∧ ∀ x, G.eval x = ∫⁻ z, F.eval (x+offset Y z) ∂copies γ n := by
  induction n with
  | zero =>
    refine ⟨F,by simpa using h,rfl,fun x => ?_⟩
    simp [offset]
  | succ n ih =>
    obtain ⟨G,hG,hz,hg⟩ := ih (fun i => Y i.succ)
    refine ⟨G.step true (Y 0),?_,?_,fun x => ?_⟩
    · have he : adjustD (fun i j => D i j - ∑ k : Fin n, Y k.succ i*Y k.succ j)
          true (Y 0) = (fun i j => D i j - ∑ k, Y k i * Y k j) := by
        funext i j
        simp [adjustD,polarity,Fin.sum_univ_succ]
        ring
      rw [←he]
      exact hG.step _ _
    · rw [←hz]
      exact funext fun x => G.avg_off _ _ x (by simp [amp])
    rw [eval_step,common_split Y (fun u => F.eval (x+u)) (F.eval_meas.comp (by fun_prop))]
    simp_rw [hg,add_assoc]

end Flow
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.Test.common
