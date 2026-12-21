import JointRounding
import JointRegionChain

open Real
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ} {z : ι → ℝ} {h ε : ℝ}

theorem sixth_pow (x : ℝ) (hx : 0 ≤ x) : (x ^ (1/6:ℝ)) ^ (6:ℕ) = x := by
  rw [←rpow_mul_natCast hx]
  norm_num

theorem uniform_pivot :
    ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ e : ℝ, 0 < e →
      ∃ δ > (0:ℝ), ∀ ε : ℝ, e ≤ ε → ε ≤ ε₀ → ∀ (ι : Type) [Fintype ι] (P : ι → ι → ℝ) (z : ι → ℝ),
        UnitData P → NearRegion P z δ → (∀ i, M-z i ≤ ε) →
          ApproxAngles P (C*ε^(1/6:ℝ)) := by
  let c := (192/D 0)^(1/6:ℝ)
  have hd := D_zero_pos
  have hc : 0 < c := by unfold c; positivity
  refine ⟨12*41*c,by positivity,D 0/192,by positivity,?_⟩
  intro e hep
  refine ⟨min e (c*e^(1/6:ℝ)/2),by positivity,?_⟩
  intro ε hel he'
  have he := hep.trans_le hel
  let h := c*ε^(1/6:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hh6 : h^6 = 192/D 0*ε := by
    unfold h c
    rw [mul_pow,sixth_pow _ (by positivity),sixth_pow _ he.le]
  have hu : h ≤ 1 := by
    apply (pow_le_pow_iff_left₀ hh.le zero_le_one (by decide : (6:ℕ) ≠ 0)).mp
    rw [hh6,one_pow,div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    linarith only [he']
  intro ι _ P z hp hreg hz
  obtain ⟨l,N,R,S,a,hg,hz'⟩ := hreg.blocks (by positivity)
  have h₁ := (min_le_left e (c*e^(1/6:ℝ)/2)).trans hel
  have h₂ : min e (c*e^(1/6:ℝ)/2) ≤ h/2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hep.le hel (by norm_num)) hc.le) (by norm_num))
  have hx : D 0*h^6/64 = 3*ε := by rw [hh6];field_simp;ring
  have ha := angles_of_blocks a hp hh hu
    (fun i j => by linarith only [hg i j,h₂]) (fun i => by linarith only [hz i,hz' i,h₁,hx])
  convert ha using 1
  unfold h
  ring

theorem finite_hierarchy :
    ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ δ > (0:ℝ), ∀ (ι : Type) [Fintype ι] (P : ι → ι → ℝ) (z : ι → ℝ),
        UnitData P → NearRegion P z δ → (∀ i, M-z i ≤ ε) →
          RoundedAt P (C*((depth ι:ℝ)+2)*ε^(1/6:ℝ)) := by
  obtain ⟨C,hC,ε₀,h₀,h⟩ := uniform_pivot
  refine ⟨C,hC,ε₀,h₀,fun ε he he' => ?_⟩
  obtain ⟨δ,hδ,h'⟩ := h ε he
  refine ⟨δ,hδ,fun ι _ P z hp hr hz => ?_⟩
  convert round_angles hp (h' ε le_rfl he' ι P z hp hr hz) (by positivity) using 1
  ring

end Lloyd.Joint
#print axioms Lloyd.Joint.finite_hierarchy
