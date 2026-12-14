import CodexAIGCWeightedTateReindex
import CodexAIGCNativeWeightedComparison

/-! Prepared, unverified: native Tate W/F reindexing and the actual GrW/F dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory

private theorem quotientEq_map_filtration {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (P Q Q' F : Submodule K V) (h : Q=Q') :
    (((F.comap P.subtype).map (gradedClass P Q)).map
      (Submodule.quotEquivOfEq (relativeSubspace P Q) (relativeSubspace P Q')
        (congrArg (relativeSubspace P) h)).toLinearMap) =
    (F.comap P.subtype).map (gradedClass P Q') := by
  apply le_antisymm
  · rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨x,hx,?_⟩
    exact (Submodule.quotEquivOfEq_mk _ _ _ x).symm
  · rintro y ⟨x,hx,rfl⟩
    refine ⟨gradedClass P Q x,⟨x,hx,rfl⟩,?_⟩
    exact Submodule.quotEquivOfEq_mk _ _ _ x

namespace BifilteredCochainComplex
variable {K : Type} [Field K]
def tateReindex (C : BifilteredCochainComplex K) (k : ℤ) : BifilteredCochainComplex K where
  complex := C.complex
  weight i := (C.weight i).shift (2*k)
  filtration i := (C.filtration i).shift k
  weight_preserves i j a := C.weight_preserves i j (a+2*k)
  filtration_preserves i j p := C.filtration_preserves i j (p+k)

def tateReindexGradedIso (C : BifilteredCochainComplex K) (k a : ℤ) :
    (C.tateReindex k).toWeightedCochainComplex.weightGraded a ≅
      C.toWeightedCochainComplex.weightGraded (a+2*k) :=
  C.toWeightedCochainComplex.weightReindexGradedIso (2*k) a

theorem tateReindexGraded_hodge (C : BifilteredCochainComplex K) (k a i p : ℤ) :
    ((((C.tateReindex k).weightGradedFiltered a).filtration i).step p).map
      (C.toWeightedCochainComplex.weightReindexGradedEquiv (2*k) a i).toLinearMap =
    ((C.weightGradedFiltered (a+2*k)).filtration i).step (p+k) := by
  change ((((C.filtration i).step (p+k)).comap ((C.weight i).step (a+2*k)).subtype).map
    (gradedClass ((C.weight i).step (a+2*k)) ((C.weight i).step (a-1+2*k)))).map
      (C.toWeightedCochainComplex.weightReindexGradedEquiv (2*k) a i).toLinearMap = _
  exact quotientEq_map_filtration _ _ _ _
    (congrArg (fun b => (C.weight i).step b) (show a-1+2*k=a+2*k-1 by omega))
end BifilteredCochainComplex

namespace BoundedNativeBifilteredCochain
def tateReindex (C : BoundedNativeBifilteredCochain) (k : ℤ) : BoundedNativeBifilteredCochain where
  bifiltered := C.bifiltered.tateReindex k
  boundedBelow := C.boundedBelow
end BoundedNativeBifilteredCochain
end CodexAIGC.MixedHodge