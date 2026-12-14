import CodexAIGCNativeGodementSectionsBifilteredGradeIso

/-! Prepared, unverified: the actual module factory's induced F on GrW
is precisely the range of ΓTotG of the original induced sheaf F step. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open NativeModuleSheaves ModuleSubcomplexFiltrations ExactFunctorFiltrations
variable {K : Type} [Field K] {X : TopCat}
local instance : (moduleSectionsComplexFunctor (K := K) (X := X)).PreservesMonomorphisms := by
  dsimp only [moduleSectionsComplexFunctor]
  infer_instance

lemma BoundedBifiltered.godementSectionsWeightGradedIso_hodge
    (C : BoundedBifiltered K X) (N a p i : ℤ) [C.complex.IsStrictlyGE N] :
    ((((C.godementSectionsBifilteredWithBound N).weightGradedFiltered a).filtration i).step p).map
      ((C.godementSectionsWeightGradedIso N a).hom.f i).hom =
    termRange (mappedSubobject (nativeGodementSectionsComplexFunctor K X)
      (C.gradedHodgeStep a p)) i := by
  let D := C.godementTotalWithBound N
  let W := D.weight.moduleSectionsSteps
  let F := D.hodge.moduleSectionsSteps
  let hW : Monotone W :=
    (mappedSubobject_monotone (moduleSectionsComplexFunctor (K := K) (X := X))).comp
      D.weight.monotone
  let hF : Antitone F := fun _ _ h =>
    mappedSubobject_monotone (moduleSectionsComplexFunctor (K := K) (X := X))
      (D.hodge.antitone h)
  let A := categoricalRangeWeightGradedIso W hW D.weight.moduleSectionsSteps_bounded a
  let E := C.godementSectionsCategoricalGradedIso N a
  let S := subquotientHodgeStep (W (a-1)) (W a) (F p) (hW (by omega))
  have hs : (termRange S i).map (E.hom.f i).hom =
      termRange (mappedSubobject (nativeGodementSectionsComplexFunctor K X)
        (C.gradedHodgeStep a p)) i := by
    have ht := C.godementSectionsCategoricalGradedIso_hodge N a p
    rw [← ht]
    exact (termRange_imageSubobject_map_iso
      (Subobject.ofLE (W a ⊓ F p) (W a) inf_le_left ≫
        cokernel.π (Subobject.ofLE (W (a-1)) (W a) (hW (by omega)))) E i).symm
  have hn : (((C.godementSectionsBifilteredWithBound N).weightGradedFiltered a).filtration i).step p =
      (termRange S i).map (A.hom.f i).hom :=
    (categoricalRangeWeightGradedIso_hodge W hW D.weight.moduleSectionsSteps_bounded
      F hF D.hodge.moduleSectionsSteps_bounded a p i).symm
  have he : ((C.godementSectionsWeightGradedIso N a).hom.f i).hom.comp
      (A.hom.f i).hom = (E.hom.f i).hom := by
    have hc : A.hom ≫ (C.godementSectionsWeightGradedIso N a).hom = E.hom := by
      change A.hom ≫ (A.inv ≫ E.hom) = E.hom
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact congrArg (fun f => (f.f i).hom) hc
  rw [hn, ← Submodule.map_comp, he]
  exact hs

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData