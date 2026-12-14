import CodexAIGCExteriorCreationContraction
import CodexAIGCExteriorFrameMetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NoncommRing

/-! Canonical anticommutation implies the pointwise Lefschetz pair bracket.
The relations used here are derived for actual exterior creation/contraction;
no sl2 bracket or metric-adjoint equality is an input field. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open ExteriorCreationContraction ExteriorFrameMetric

section RingIdentity
variable {A : Type*} [Ring A]

theorem carPair_commutator (a b c d : A)
    (hca : c * a = 1 - a * c) (hdb : d * b = 1 - b * d)
    (hda : d * a = -(a * d)) (hcb : c * b = -(b * c)) :
    (a * b) * (d * c) - (d * c) * (a * b) = a * c + b * d - 1 := by
  have h : d * c * a * b = 1 - b * d - a * c + a * b * d * c := by
    calc
      d * c * a * b = d * (c * a) * b := by noncomm_ring
      _ = d * (1 - a * c) * b := by rw [hca]
      _ = d * b - (d * a) * (c * b) := by noncomm_ring
      _ = d * b - a * d * b * c := by rw [hda, hcb]; noncomm_ring
      _ = d * b - a * (d * b) * c := by noncomm_ring
      _ = (1 - b * d) - a * (1 - b * d) * c := by rw [hdb]
      _ = 1 - b * d - a * c + a * b * d * c := by noncomm_ring
  rw [show (d * c) * (a * b) = d * c * a * b by noncomm_ring, h]
  noncomm_ring
theorem carPair_number_creation (a b c d : A)
    (hca : c * a = 1 - a * c) (hda : d * a = -(a * d))
    (hba : b * a = -(a * b)) (ha2 : a * a = 0) :
    (a * c + b * d - 1) * a - a * (a * c + b * d - 1) = a := by
  have h1 : a * c * a = a - a * a * c := by
    calc
      a * c * a = a * (c * a) := by noncomm_ring
      _ = a * (1 - a * c) := by rw [hca]
      _ = a - a * a * c := by noncomm_ring
  have h2 : b * d * a = -(b * a * d) := by
    calc
      b * d * a = b * (d * a) := by noncomm_ring
      _ = b * (-(a * d)) := by rw [hda]
      _ = -(b * a * d) := by noncomm_ring
  calc
    (a * c + b * d - 1) * a - a * (a * c + b * d - 1) =
      a * c * a + b * d * a - a * a * c - a * b * d := by noncomm_ring
    _ = a - a * a * c - b * a * d - a * a * c - a * b * d := by rw [h1, h2]; noncomm_ring
    _ = a := by rw [ha2, hba]; noncomm_ring

theorem carPair_degree_raising (a b c d : A)
    (hca : c * a = 1 - a * c) (hdb : d * b = 1 - b * d)
    (hda : d * a = -(a * d)) (hcb : c * b = -(b * c))
    (hba : b * a = -(a * b)) (ha2 : a * a = 0) (hb2 : b * b = 0) :
    (a * b) * (a * c + b * d - 1) - (a * c + b * d - 1) * (a * b) =
      -(a * b + a * b) := by
  have hA := carPair_number_creation a b c d hca hda hba ha2
  have hab : a * b = -(b * a) := by rw [hba]; simp
  have hB : (a * c + b * d - 1) * b - b * (a * c + b * d - 1) = b := by
    simpa only [add_comm (b * d) (a * c)] using
      carPair_number_creation b a d c hdb hcb hab hb2
  calc
    (a * b) * (a * c + b * d - 1) - (a * c + b * d - 1) * (a * b) =
      -(((a * c + b * d - 1) * a - a * (a * c + b * d - 1)) * b +
        a * ((a * c + b * d - 1) * b - b * (a * c + b * d - 1))) := by noncomm_ring
    _ = -(a * b + a * b) := by rw [hA, hB]

theorem carPair_degree_lowering (a b c d : A)
    (hca : c * a = 1 - a * c) (hdb : d * b = 1 - b * d)
    (hda : d * a = -(a * d)) (hcb : c * b = -(b * c))
    (hdc : d * c = -(c * d)) (hc2 : c * c = 0) (hd2 : d * d = 0) :
    (d * c) * (a * c + b * d - 1) - (a * c + b * d - 1) * (d * c) =
      d * c + d * c := by
  have hac : a * c = 1 - c * a := by rw [hca]; noncomm_ring
  have hbd : b * d = 1 - d * b := by rw [hdb]; noncomm_ring
  have hbc : b * c = -(c * b) := by rw [hcb]; simp
  have had : a * d = -(d * a) := by rw [hda]; simp
  have hcd : c * d = -(d * c) := by rw [hdc]; simp
  have hprime : c * a + d * b - 1 = -(a * c + b * d - 1) := by
    rw [hca, hdb]
    noncomm_ring
  have hC' := carPair_number_creation c d a b hac hbc hdc hc2
  rw [hprime] at hC'
  have hD' : (c * a + d * b - 1) * d - d * (c * a + d * b - 1) = d := by
    simpa only [add_comm (d * b) (c * a)] using
      carPair_number_creation d c b a hbd had hcd hd2
  rw [hprime] at hD'
  have hC : (a * c + b * d - 1) * c - c * (a * c + b * d - 1) = -c := by
    calc
      _ = -((-(a * c + b * d - 1)) * c - c * (-(a * c + b * d - 1))) := by noncomm_ring
      _ = -c := by rw [hC']
  have hD : (a * c + b * d - 1) * d - d * (a * c + b * d - 1) = -d := by
    calc
      _ = -((-(a * c + b * d - 1)) * d - d * (-(a * c + b * d - 1))) := by noncomm_ring
      _ = -d := by rw [hD']
  calc
    (d * c) * (a * c + b * d - 1) - (a * c + b * d - 1) * (d * c) =
      -(((a * c + b * d - 1) * d - d * (a * c + b * d - 1)) * c +
        d * ((a * c + b * d - 1) * c - c * (a * c + b * d - 1))) := by noncomm_ring
    _ = d * c + d * c := by rw [hD, hC]; noncomm_ring

end RingIdentity

variable {ι M : Type*} [DecidableEq ι]
  [AddCommGroup M] [Module ℝ M]

def frameCreation (b : Module.Basis ι ℝ M) (i : ι) := creation (b i)
def frameContraction (b : Module.Basis ι ℝ M) (i : ι) := contraction (b.coord i)

theorem frame_contraction_creation (b : Module.Basis ι ℝ M) (i j : ι) :
    frameContraction b i * frameCreation b j + frameCreation b j * frameContraction b i =
      if i = j then (1 : Module.End ℝ (ExteriorAlgebra ℝ M)) else 0 := by
  have h := contraction_creation (b.coord i) (b j)
  change frameContraction b i * frameCreation b j + frameCreation b j * frameContraction b i =
    (b.coord i (b j)) • (1 : Module.End ℝ (ExteriorAlgebra ℝ M)) at h
  simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm] using h

def pairRaising (b : Module.Basis ι ℝ M) (i j : ι) := frameCreation b i * frameCreation b j
def pairLowering (b : Module.Basis ι ℝ M) (i j : ι) := frameContraction b j * frameContraction b i
def pairCartan (b : Module.Basis ι ℝ M) (i j : ι) :=
  frameCreation b i * frameContraction b i + frameCreation b j * frameContraction b j - 1

theorem frame_pair_commutator (b : Module.Basis ι ℝ M) {i j : ι} (hij : i ≠ j) :
    pairRaising b i j * pairLowering b i j - pairLowering b i j * pairRaising b i j =
      pairCartan b i j := by
  apply carPair_commutator
  · exact eq_sub_iff_add_eq.mpr (by simpa using frame_contraction_creation b i i)
  · exact eq_sub_iff_add_eq.mpr (by simpa using frame_contraction_creation b j j)
  · exact eq_neg_iff_add_eq_zero.mpr (by simpa [Ne.symm hij] using frame_contraction_creation b j i)
  · exact eq_neg_iff_add_eq_zero.mpr (by simpa [hij] using frame_contraction_creation b i j)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

omit [AddCommGroup M] [Module ℝ M] [DecidableEq ι] in
theorem basisMetric_orthonormal (b : OrthonormalBasis ι ℝ E) (x y : E) :
    basisMetric b.toBasis x y = inner ℝ x y := by
  simpa only [basisMetric_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
    real_inner_comm] using b.sum_inner_mul_inner x y

end CodexAIGC.MixedHodge.KahlerCovectorOperators