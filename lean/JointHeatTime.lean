import JointHeatStein
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {q : Bool} {F : Flow κ a} {f : Field κ}

namespace Flow
variable (F : Flow κ a)

omit [Fintype κ] in
theorem change_curve (q : Bool) (y x u v : κ → ℝ) (z : ℝ) :
    ∃ u' v' : κ → ℝ, (∀ t, move q y t (curve x u v t) z = curve x u' v' t) ∧
      ∀ t i, drift q y u v i t z = vel u' v' t i := by
  cases q
  · refine ⟨u,v+z • y,fun t => ?_,fun t i => ?_⟩
    · ext i
      simp [move,amp,curve]
      ring
    simp [drift,vel,changeAmp]
    ring
  refine ⟨u+z • y,v,fun t => ?_,fun t i => ?_⟩
  · ext i
    simp [move,amp,curve]
    ring
  simp [drift,vel,changeAmp]
  ring

theorem next_time (q : Bool) (y x u v : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => avg q y F.f s (curve x u v s))
      (F.nextT q y t (curve x u v t) +
        ∑ i, avg q y (F.g i) t (curve x u v t)*vel u v t i) t := by
  let w := fun s => (s,curve x u v s)
  have hw : Continuous w := by unfold w curve;fun_prop
  let h := fun (i : κ) s z => F.g i s (move q y s (curve x u v s) z)*drift q y u v i s z
  have hg (i : κ) : Regular (h i) :=
    (((F.regG i).regular q y).comp hw).mul (drift_regular q y u v i)
  have hT := (F.regT.regular q y).comp hw
  have hd (z r : ℝ) :
      HasDerivAt (fun s => F.f s (move q y s (curve x u v s) z))
        (F.T r (move q y r (curve x u v r) z) + ∑ i, h i r z) r := by
    obtain ⟨u',v',he,hk⟩ := change_curve q y x u v z
    unfold h
    simp_rw [he,hk]
    exact F.time _ _ _ _
  have hs := Regular.sum univ hg
  have ha := ((F.reg.regular q y).comp hw).deriv (hT.add hs) hd t
  rw [integral_add (hT.int t) (hs.int t),Regular.sum_integral hg] at ha
  unfold h at ha
  simp_rw [F.drift_cost q y u v,sum_add_distrib,←mul_sum] at ha
  rw [nextT,add_assoc,add_comm (speed t * _)]
  exact ha

end Flow
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.next_time
