import SmoothAxis
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem planeLog {a b : E} (h : a ≠ b) (x : ℝ) :
    Real.log (planeDensity a b x) =
    -(1/2)*((x+offset a b)/‖a-b‖)^2 - Real.log (‖a-b‖*normalMass) := by
  rw [planeDensity,Real.log_div (bell_pos _).ne' (mul_pos (length_pos h) normalMass_pos).ne',
    bell,Real.log_exp]

theorem segment_factor (h : A i ≠ A j) (m : ℕ) (s t z : ℝ) :
    softPath A i j m s t z =
    Real.log (smoothTie A i j m (z*t) ((1-z)*s)) -
    Real.log (planeDensity (A i) (A j) s) -
    ((s+offset (A i) (A j))*(s+t)/‖A i-A j‖^2)*z +
    (s+t)^2/(2*‖A i-A j‖^2)*z^2 := by
  rw [smoothTie,Real.log_mul (plane_pos h _).ne' (softT_pos ..).ne',
    planeLog h,planeLog h,softPath]
  ring

theorem segment_deriv (h : A i ≠ A j) (m : ℕ) (s t : ℝ) :
    HasDerivAt (fun z => smoothTie A i j m (z*t) ((1-z)*s))
      (t*partialV A i j m 0 s - s*partialW A i j m 0 s) 0 := by
  have hv (u : ℝ) : HasDerivAt (fun z => z*t) t u := by
    simpa using (hasDerivAt_id' u).mul_const t
  have hw (u : ℝ) : HasDerivAt (fun z => (1-z)*s) (-s) u := by
    simpa using ((hasDerivAt_id' u).const_sub (1:ℝ)).mul_const s
  simpa only [zero_mul,sub_zero,one_mul,neg_mul,neg_zero,add_zero,sub_eq_add_neg] using
    smooth_deriv h m hv hw 0

def smoothSection (h : A i ≠ A j) (m : ℕ) :
    SectionData (smoothAxis h m) (smoothAxis h.symm m) ‖A i-A j‖ where
  H := softPath A i j m
  continuous z := (softT_cont A i j m (continuous_const.mul continuous_snd)
    (continuous_const.mul continuous_fst)).log (fun _ => (softT_pos ..).ne')
  concave s t _ _ := softPath_concave .. 
  factor s t _ _ := by
    refine ⟨fun z => smoothTie A i j m (z*t) ((1-z)*s),
      Real.log (planeDensity (A i) (A j) s),
      (s+offset (A i) (A j))*(s+t)/‖A i-A j‖^2,
      ?_,?_,segment_deriv h m s t,segment_factor h m s t⟩
    · change smoothTie A i j m _ _ = smoothTie A i j m 0 s
      rw [zero_mul,sub_zero,one_mul]
    change smoothTie A i j m _ _ = smoothTie A j i m 0 t
    rw [smooth_flip h,one_mul,sub_self,zero_mul]

def reverseSection (h : A i ≠ A j) (m : ℕ) :
    SectionData (smoothAxis h.symm m) (smoothAxis h m) ‖A i-A j‖ :=
  norm_sub_rev (A j) (A i) ▸ smoothSection h.symm m

end Lloyd.Geometry
#print axioms Lloyd.Geometry.smoothSection
