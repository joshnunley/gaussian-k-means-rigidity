import CorrectedMoments
import SmoothSegment
import Rigidity
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


def diagonal (A : ι → E) (i : ι) := cellMass A i - perimeter A i
def faceMatrix (A : ι → E) (i j : ι) :=
  if i=j then diagonal A i else tie A i j 0 0

theorem face_rows (A : ι → E) (i : ι) :
    ∑ j, faceMatrix A i j = cellMass A i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i, faceMatrix A i j = perimeter A i := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [faceMatrix,if_neg (Finset.mem_erase.mp hj).1.symm]
  rw [hs,faceMatrix,if_pos rfl,diagonal,sub_add_cancel]

theorem reverse_limit (ha : Function.Injective A) (hij : i ≠ j) (hc : Centroidal A) :
    Tendsto (fun m => (smoothAxis (ha.ne hij).symm m).E ‖A i-A j‖) atTop
      (𝓝 (diagonal A j)) := by
  rw [norm_sub_rev]
  exact axis_limit ha hij.symm hc

structure Stream (A : ι → E) (i j : ι) where
  ha : Function.Injective A
  hij : i ≠ j
  hc : Centroidal A
  hi : 0 < diagonal A i
  hj : 0 < diagonal A j
  seq : ℕ → ℕ
  grows : Tendsto seq atTop atTop
  left : ∀ n, 0 < (smoothAxis (ha.ne hij) (seq n)).E ‖A i-A j‖
  right : ∀ n, 0 < (smoothAxis (ha.ne hij).symm (seq n)).E ‖A i-A j‖

theorem stream_exists (ha : Function.Injective A) (hij : i ≠ j) (hc : Centroidal A)
    (hi : 0 < diagonal A i) (hj : 0 < diagonal A j) : Nonempty (Stream A i j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((axis_limit ha hij hc).eventually (lt_mem_nhds hi)).and
     ((reverse_limit ha hij hc).eventually (lt_mem_nhds hj)))
  exact ⟨ha,hij,hc,hi,hj,(fun n => n+N),tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id,
    (fun n => (hN _ (Nat.le_add_left N n)).1),fun n => (hN _ (Nat.le_add_left N n)).2⟩

def Stream.layers (U : Stream A i j) : Layers where
  A n := smoothAxis (U.ha.ne U.hij) (U.seq n)
  B n := smoothAxis (U.ha.ne U.hij).symm (U.seq n)
  l _ := ‖A i-A j‖
  P n := smoothSection (U.ha.ne U.hij) (U.seq n)
  Q n := reverseSection (U.ha.ne U.hij) (U.seq n)
  length _ := length_pos (U.ha.ne U.hij)
  posa := U.left
  posb := U.right
  matchw n := smooth_flip (U.ha.ne U.hij) (U.seq n) 0 0
  Di := diagonal A i
  Dj := diagonal A j
  w := tie A i j 0 0
  posi := U.hi
  posj := U.hj
  limi := (axis_limit U.ha U.hij U.hc).comp U.grows
  limj := (reverse_limit U.ha U.hij U.hc).comp U.grows
  limw := smooth_limit (U.ha.ne U.hij) (regular_zero U.ha U.hij)
    U.grows tendsto_const_nhds tendsto_const_nhds

end Lloyd.Geometry
#print axioms Lloyd.Geometry.stream_exists
#print axioms Lloyd.Geometry.Stream.layers
