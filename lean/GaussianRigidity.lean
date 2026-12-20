import TrueLimits
import GaussianLayers
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


def Stream.limitPair (U : Stream A i j) (fac : ∀ r s, r ≠ s → Facet A r s) :
    LimitPair U.layers where
  f := trueProfile (U.ha.ne U.hij) U.hij fac
  g := trueProfile (U.ha.ne U.hij).symm U.hij.symm fac
  d := ‖A i-A j‖
  H := logPath A i j
  dpos := length_pos (U.ha.ne U.hij)
  limd := tendsto_const_nhds
  ftail _ ha := tail_convergence (U.ha.ne U.hij) U.hij fac U.grows ha
  gtail _ ha := tail_convergence (U.ha.ne U.hij).symm U.hij.symm fac U.grows ha
  fvalue a _ := value_convergence (U.ha.ne U.hij) U.hij fac U.grows a
  gvalue a _ := value_convergence (U.ha.ne U.hij).symm U.hij.symm fac U.grows a
  content _ _ _ _ ha hb _ hz := path_convergence (U.ha.ne U.hij) U.hij fac U.grows ha hb hz

def Stream.law (U : Stream A i j) (fac : ∀ r s, r ≠ s → Facet A r s) :
    SectionLaw A (cellMass A) i j U.layers where
  D := U.limitPair fac
  mass_i := win_mass U.ha U.hij
  mass_j := win_mass U.ha U.hij.symm
  strict s _ hs := (tie_pos (U.ha.ne U.hij)).mpr (strict_content hs)
  equality s _ hp hq hz := by
    have hj : 0 < content A i j s 0 := by
      rw [← true_flip (U.ha.ne U.hij)]
      exact (tie_pos (U.ha.ne U.hij).symm).mp hq
    exact zero_gap_sections ((tie_pos (U.ha.ne U.hij)).mp hp) hj hz

def Stream.data (U : Stream A i j) :
    PairData A (cellMass A) (faceMatrix A) i j where
  U := U.layers
  first := (if_pos (rfl : i=i)).symm
  second := (if_pos (rfl : j=j)).symm
  weight := (if_neg U.hij).symm
  facet hp := by
    rw [faceMatrix,if_neg U.hij] at hp
    exact patch_from_content U.ha U.hij ((tie_pos (U.ha.ne U.hij)).mp hp)
  sections := U.law

/-- Gaussian rigidity. No auxiliary analytic data are assumed.
The face matrix, centering, probabilities and all comparisons are
built from the tuple in the original space. -/
theorem gaussian_rigidity [Nontrivial ι] (ha : Function.Injective A) (hc : Centroidal A)
    (ht : TwoSite (faceMatrix A)) :
    (∀ i j, faceMatrix A i j = cellMass A i * cellMass A j) ∧
    (∀ i, cellMass A i = 1/(Fintype.card ι : ℝ)) ∧
    (∑ i, A i = 0) ∧ ∃ t : ℝ, 0 < t ∧ simplexGram A t := by
  apply rigidity ha (fun i => win_pos ha i) (total_mass ha) (weighted_center ha hc) (face_rows A) _ ht
  intro i j hij hi hj
  rw [faceMatrix,if_pos rfl] at hi hj
  exact (Classical.choice (stream_exists ha hij hc hi hj)).data

end Lloyd.Geometry
#print axioms Lloyd.Geometry.gaussian_rigidity
