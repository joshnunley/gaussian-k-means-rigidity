import JointArcJoin
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m i : ℕ} {s t h : ℝ} {v : ℕ → E}

namespace Chords
variable (a : Chords m v h)
include a

theorem close (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i ≤ m, dist (v i) (path m v t) ≤ 4*h := by
  obtain ⟨i,hi,he⟩ := a.near (mul_nonneg (Nat.cast_nonneg _) ht.1)
    (mul_le_of_le_one_right (Nat.cast_nonneg m) ht.2)
  have hd := point_lip (show 1/2 ≤ ‖v i‖ by rw [a.unit i hi];norm_num) (a.rescale ht)
  rw [point_fixed (a.unit i hi)] at hd
  exact ⟨i,hi,hd.trans (mul_le_mul_of_nonneg_left he (by norm_num))⟩

theorem length : LengthLe (path m v) (4*m*h) := by
  intro u hu hu' n
  have he (i : ℕ) (_ : i ∈ range n) :
      dist (path m v (u i)) (path m v (u (i+1))) ≤ (u (i+1)-u i)*(4*m*h) := by
    have hi := line_lip a.edge (mul_nonneg (Nat.cast_nonneg _) (hu' i).1)
      (mul_le_mul_of_nonneg_left (hu (Nat.le_succ i)) (Nat.cast_nonneg _))
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (hu' (i+1)).2)
    refine (point_lip (a.rescale (hu' i)) (a.rescale (hu' (i+1)))).trans ?_
    exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  refine (sum_le_sum he).trans ?_
  rw [←sum_mul,sum_range_sub]
  have hh := a.nn
  exact mul_le_of_le_one_left (by positivity) (by linarith only [(hu' n).2,(hu' 0).1])

end Chords

def Modulus (score : E → ℝ) (δ τ : ℝ) : Prop :=
  ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → dist x y ≤ δ → score x - score y ≤ τ

theorem join {score : E → ℝ} {δ ε b L : ℝ} (a : Chords m v h)
    (he : |⟪v 0,v m⟫| ≤ b) (hv : ∀ i ≤ m, M-score (v i) ≤ ε/2)
    (hc : Modulus score δ (ε/2)) (hh : 4*h ≤ δ) (hl : 4*m*h ≤ L) :
    ShortPath score b ε L := by
  refine ⟨path m v,a.continuous,fun t ht he' n => (a.length t ht he' n).trans hl,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,hd⟩ := a.close ht
    have hn := point_unit (a.rescale ht)
    refine ⟨hn,?_⟩
    have hx := hc _ (path m v t) (a.unit i hi) hn (hd.trans hh)
    linarith only [hv i hi,hx]
  rwa [a.at_zero,a.at_one]

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.join
