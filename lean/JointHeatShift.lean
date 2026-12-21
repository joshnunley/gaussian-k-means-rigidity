import JointHeatAverage
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {q : Bool} {F : Flow κ a} {f : Field κ}

theorem average_shift {g : κ → Field κ} (hf : Controlled f) (hg : ∀ i, Controlled (g i))
    (hd : ∀ t (x w : κ → ℝ) (r : ℝ), HasDerivAt (fun s : ℝ => f t (x + s • w))
      (∑ i, g i t (x+r • w)*w i) r)
    (q : Bool) (y : κ → ℝ) (t : ℝ) (x w : κ → ℝ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => avg q y f t (x+s • w))
      (∑ i, avg q y (g i) t (x+r • w)*w i) r := by
  let v := fun s : ℝ => (t,x+s • w)
  have hv : Continuous v := by unfold v;fun_prop
  let h := fun (i : κ) (s z : ℝ) => g i t (move q y t (x+s • w) z)*w i
  have hi (i : κ) : Regular (h i) :=
    (((hg i).regular q y).comp hv).mul (Regular.scalar continuous_const)
  have hm (z s : ℝ) : move q y t (x+s • w) z = move q y t x z + s • w :=
    add_right_comm _ _ _
  have hj (z s : ℝ) : HasDerivAt (fun u : ℝ => f t (move q y t (x+u • w) z))
      (∑ i, h i s z) s := by
    unfold h
    simp_rw [hm]
    exact hd _ _ _ _
  have he := ((hf.regular q y).comp hv).deriv (Regular.sum univ hi) hj r
  rw [Regular.sum_integral hi] at he
  unfold h at he
  simp_rw [integral_mul_const] at he
  exact he

theorem Flow.avg_sum (F : Flow κ a) (q : Bool) (y : κ → ℝ) (t : ℝ) (x : κ → ℝ) :
    ∑ i, avg q y (F.g i) t x = a*avg q y F.f t x := by
  unfold avg
  rw [←integral_finsetSum _ (fun i _ => (F.regG i).moved q y t x)]
  simp_rw [F.total,integral_const_mul]

theorem Flow.avg_pos (F : Flow κ a) (q : Bool) (y : κ → ℝ) (t : ℝ) (x : κ → ℝ) :
    0 < avg q y F.f t x := by
  rw [avg,integral_pos_iff_support_of_nonneg (fun _ => (F.pos _ _).le)
    (F.reg.moved q y t x)]
  have hu : Function.support (fun z => F.f t (move q y t x z)) = Set.univ :=
    Set.eq_univ_of_forall fun z => (F.pos _ _).ne'
  rw [hu,measure_univ]
  exact zero_lt_one

end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.average_shift
