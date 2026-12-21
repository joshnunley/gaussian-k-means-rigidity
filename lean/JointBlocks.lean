import JointSigns

open Finset Function
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {G P : ι → ι → ℝ} {i j k : ι} {r s t : ℝ}

def clip (P : ι → ι → ℝ) (r : ℝ) (i j : ι) := phase (P i j) * min r |P i j|

def Increments (P : ι → ι → ℝ) := ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    PSD (fun i j => clip P t i j - clip P s i j)

theorem block_psd [DecidableEq ι] (a : ι → ι) (σ : ι → ℝ) (hr : 0 ≤ r) :
    PSD (fun i j => if a i = a j then r*(σ i*σ j) else 0) := by
  intro v
  have he (i j : ι) :
      v i * v j * (if a i = a j then r*(σ i*σ j) else 0) =
        ∑ k, r * (if a i = k then v i*σ i else 0) * (if a j = k then v j*σ j else 0) := by
    simp only [mul_ite,mul_zero,ite_mul,zero_mul]
    by_cases h : a i = a j
    · rw [if_pos h,h]
      simp
      ring
    rw [if_neg h]
    symm
    refine sum_eq_zero fun k _ => ?_
    split_ifs <;> simp_all
  unfold bil
  simp_rw [he]
  rw [show (∑ i, ∑ j, ∑ k, r * (if a i = k then v i*σ i else 0) *
        (if a j = k then v j*σ j else 0)) =
      ∑ k, r * (∑ i, if a i = k then v i*σ i else 0)^2 from ?_]
  · exact sum_nonneg fun _ _ => mul_nonneg hr (sq_nonneg _)
  have aux (i : ι) := sum_comm (s:=univ) (t:=univ) (f:=fun j k =>
    r * (if a i = k then v i*σ i else 0) * (if a j = k then v j*σ j else 0))
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [sq,←mul_sum,←sum_mul,mul_assoc]

theorem clip_step (hp : UnitData P) (hh : Hierarchy P)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (h : ∀ i j, s < |P i j| → t ≤ |P i j|) :
    PSD (fun i j => clip P t i j - clip P s i j) := by
  classical
  obtain ⟨σ,hσ,he,hu⟩ := hh
  obtain ⟨a,_,ha⟩ := anchors (fun i j => t ≤ |P i j|) (fun i => by simpa [hp.diag] using ht)
    (fun i j hij => by rw [hp.sym j];exact hij)
    (fun i j k hij hjk => (le_min hij hjk).trans (hu i k j))
  have heq : (fun i j => clip P t i j - clip P s i j) =
      (fun i j => if a i = a j then (t-s)*(σ i*σ j) else 0) := by
    funext i j
    unfold clip
    by_cases hx : t ≤ |P i j|
    · rw [if_pos ((ha _ _).mp hx),min_eq_left hx,min_eq_left (hst.le.trans hx)]
      have ht' := (hs.trans_lt hst).trans_le hx
      have hy : phase (P i j) = σ i*σ j := by
        apply mul_right_cancel₀ ht'.ne'
        rw [phase_abs,←he i j]
        linarith only [congrArg (fun x : ℝ => x*(σ j*σ j)*P i j) (hσ i),
          congrArg (fun x : ℝ => x*P i j) (hσ j)]
      rw [hy];ring
    have hl := le_of_not_gt (mt (h i j) hx)
    rw [if_neg (mt (ha _ _).mpr hx),min_eq_right (hl.trans hst.le),min_eq_right hl,sub_self]
  rw [heq]
  exact block_psd a σ (sub_nonneg.mpr hst.le)

end Lloyd.Joint
#print axioms Lloyd.Joint.block_psd
#print axioms Lloyd.Joint.clip_step

