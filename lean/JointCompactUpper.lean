import JointTarget
open Real Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial
variable {ι : Type} [Fintype ι] {w z : ι → ℝ} {P : ι → ι → ℝ}
    {n d : ℕ → ℕ} {U η τ β p r δ : ℝ}


def AllPersistent (n d : ℕ → ℕ) :=
  ∀ (m : ℕ) (P : Fin (m+1) → Fin (m+1) → ℝ) z, Persistent n d P z → Region P z

theorem upper_from_persistence (a : Regime n d) (h : AllPersistent n d) : Upper n d := by
  classical
  intro m e he
  choose r hr hf using test_exists (h m) he
  obtain ⟨S,hS⟩ := (isCompact_closedBall (0:Target (Fin (m+1))) 224).elim_finite_subcover
    (fun T => Metric.ball T (r T)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (hr x)⟩)
  have hs := typical_finset (n := n) (d := d) S
    (fun T _ X => LocalTest T e (r T) X) (fun T _ => hf T)
  apply ((score_bounded a).and hs).mono
  rintro k X ⟨hx,hy⟩ V hv
  obtain ⟨T,hT,hh⟩ := Set.mem_iUnion₂.mp (hS (observed_bound hx hv))
  exact hy T hT V hv hh

theorem upper_iff_persistence (a : Regime n d) : Upper n d ↔ AllPersistent n d := by
  refine ⟨?_,upper_from_persistence a⟩
  intro hu m P z hp e he
  have h : 0 < e/3 := by positivity
  obtain ⟨k,X,hX,V,⟨hv,hg⟩,hz⟩ := hp.meets h (hu m _ h)
  change ∀ i j, |listGram V i j - P i j| ≤ e/3 at hg
  obtain ⟨r,N,R,S,hb,hg',hz'⟩ := (hX V hv).blocks h
  refine ⟨r,N,R,S,hb,fun i j => ?_,fun i => ?_⟩
  · linarith only [hg i j,hg' i j,abs_sub_le (gram R N i j) (listGram V i j) (P i j)]
  have hi := hz' i
  rw [Function.comp_apply] at hi
  linarith only [hz i,hi]

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.upper_iff_persistence
