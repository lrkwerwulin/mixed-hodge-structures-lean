import CodexAIGCNativeTateReindex
import CodexAIGCNativeFilteredTateReindex
import CodexAIGCGeneralHodgeComplexMorphisms

/-! Prepared, unverified: genuine filtered maps for the Tate GrW dictionary,
and the resulting exact induced cohomology F transport. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace BoundedNativeBifilteredCochain

def tateGradedFilteredHom (C : BoundedNativeBifilteredCochain) (k a : ℤ) :
    NativeFilteredCochain.Hom ((C.tateReindex k).nativeGraded a)
      ((C.nativeGraded (a+2*k)).tateReindex k) where
  chain := (C.bifiltered.tateReindexGradedIso k a).hom
  preserves n p := by
    exact (C.bifiltered.tateReindexGraded_hodge k a n p).le

def tateGradedFilteredInv (C : BoundedNativeBifilteredCochain) (k a : ℤ) :
    NativeFilteredCochain.Hom ((C.nativeGraded (a+2*k)).tateReindex k)
      ((C.tateReindex k).nativeGraded a) where
  chain := (C.bifiltered.tateReindexGradedIso k a).inv
  preserves n p := by
    have h := C.bifiltered.tateReindexGraded_hodge k a n p
    exact ((Submodule.map_symm_eq_iff
      (HomologicalComplex.Hom.isoApp (C.bifiltered.tateReindexGradedIso k a) n).toLinearEquiv).mpr h).le

theorem tateGraded_cohomologyFiltration_map (C : BoundedNativeBifilteredCochain)
    (k a n p : ℤ) :
    ((((C.tateReindex k).nativeGraded a).cohomologyFiltration n).step p).map
      (HomologicalComplex.homologyMap (C.bifiltered.tateReindexGradedIso k a).hom n).hom =
    ((C.nativeGraded (a+2*k)).cohomologyFiltration n).step (p+k) := by
  have hf := (C.tateGradedFilteredHom k a).cohomology_preserves n p
  have hb := (C.tateGradedFilteredInv k a).cohomology_preserves n p
  apply le_antisymm hf
  let E := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ)
    (ComplexShape.up ℤ) n).mapIso (C.bifiltered.tateReindexGradedIso k a)).toLinearEquiv
  intro y hy
  refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
  exact hb ⟨y, hy, rfl⟩

end BoundedNativeBifilteredCochain
end CodexAIGC.MixedHodge
