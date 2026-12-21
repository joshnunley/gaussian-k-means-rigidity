import JointKernel

open Real
noncomputable section
namespace Lloyd.Joint

/-- An additive angle function on a half turn, normalized by its
endpoint. No regularity beyond nonnegativity is needed. -/
structure HalfTurn (F : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ F x
  last : F π = 1
  add : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ π → F (x+y) = F x + F y

namespace HalfTurn
variable {F : ℝ → ℝ} (a : HalfTurn F)
include a

theorem mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) : F x ≤ F y := by
  have h := a.add x (y-x) hx (sub_nonneg.mpr hxy) (by linarith)
  rw [add_sub_cancel] at h
  linarith only [h,a.nn (y-x)]

theorem multiple {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (hk : k*h ≤ π) :
    F (k*h) = k*F h := by
  induction k with
  | zero =>
    have h0 := a.add 0 0 le_rfl le_rfl (by simpa using pi_pos.le)
    simp only [add_zero] at h0
    simp only [Nat.cast_zero,zero_mul]
    linarith only [h0]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hk ⊢
    rw [a.add _ _ (by positivity) hh hk, ih (by linarith)]
    ring

theorem lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π) : x/π ≤ F x := by
  by_contra! h
  have hp := pi_pos
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(x/π-F x))
  have hgap := sub_pos.mpr h
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
  let t := π/(n:ℝ)
  have ht : 0 < t := by unfold t;positivity
  have he : (n:ℝ)*t = π := by unfold t;field_simp
  have hft := a.multiple ht.le n he.le
  rw [he,a.last] at hft
  let k := ⌊x/t⌋₊
  have hk : (k:ℝ)*t ≤ x := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hk' : x < ((k:ℝ)+1)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hlow := a.mono (show 0 ≤ (k:ℝ)*t by positivity) hk hu
  rw [a.multiple ht.le k (hk.trans hu)] at hlow
  have hkn : (k:ℝ) ≤ n*F x := by
    linarith only [mul_le_mul_of_nonneg_left hlow hn0.le,
      congrArg (fun y : ℝ => k*y) hft]
  have hn' := (div_lt_iff₀ hgap).mp hn
  have hx' : (n:ℝ)*(x/π) < k+1 := by
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hp).mpr
    linarith only [mul_lt_mul_of_pos_left hk' hn0,congrArg (fun y : ℝ => ((k:ℝ)+1)*y) he]
  linarith only [hkn,hx',hn']

theorem value {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π) : F x = x/π := by
  have h := a.add x (π-x) hx (sub_nonneg.mpr hu) (by linarith)
  rw [add_sub_cancel,a.last] at h
  have he := a.lower (sub_nonneg.mpr hu) (show π-x ≤ π by linarith)
  rw [sub_div,div_self pi_pos.ne'] at he
  linarith only [h,he,a.lower hx hu]

end HalfTurn
end Lloyd.Joint
#print axioms Lloyd.Joint.HalfTurn.value
