import CodexAIGCSpectralEOneCycleDictionary
import CodexAIGCNativeGodementSectionsGradedProjection
import CodexAIGCNativeGodementSectionsStepComposition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.GodementStepProjection
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.ModuleSubcomplexFiltrations MixedHodge.ExactFunctorFiltrations
variable {K : Type} [Field K] {X : TopCat}
local instance : (moduleSectionsComplexFunctor (K := K) (X := X)).PreservesMonomorphisms := by
  dsimp only [moduleSectionsComplexFunctor]
  infer_instance

theorem eq_arrow {A : Type*} [Category A] {C : A} (P Q : Subobject C) (h : P = Q) :
    (eqToIso (congrArg (fun S : Subobject C => (S : A)) h)).hom ≫ Q.arrow = P.arrow := by
  subst Q
  simp

def stepIso (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] (a : ℤ) :
    (nativeGodementSectionsComplexFunctor K X).obj (C.weight.step a : Complex K X) ≅
      (C.godementSectionsWeightedWithBound N).weighted.weightSubcomplex a := by
  let D := C.godementTotalWithBound N
  let W := D.weight.moduleSectionsSteps
  let hW : Monotone W :=
    (mappedSubobject_monotone (moduleSectionsComplexFunctor (K := K) (X := X))).comp D.weight.monotone
  let hb := D.weight.moduleSectionsSteps_bounded
  exact (mappedSubobjectIso (nativeGodementSectionsComplexFunctor K X) (C.weight.step a)).symm ≪≫
    eqToIso (congrArg (fun S : Subobject ((nativeGodementSectionsComplexFunctor K X).obj C.complex) =>
      (S : CochainComplex (ModuleCat K) ℤ)) (C.godementSectionsStep_eq N a).symm) ≪≫
    weightedStepIso W hW hb a

theorem stepIso_inclusion (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] (a : ℤ) :
    (stepIso C N a).hom ≫
      (((C.godementSectionsWeightedWithBound N).weighted.weightInclusion a).chainMap) =
    (nativeGodementSectionsComplexFunctor K X).map (C.weight.step a).arrow := by
  let D := C.godementTotalWithBound N
  let W := D.weight.moduleSectionsSteps
  let hW : Monotone W :=
    (mappedSubobject_monotone (moduleSectionsComplexFunctor (K := K) (X := X))).comp D.weight.monotone
  let hb := D.weight.moduleSectionsSteps_bounded
  let F := nativeGodementSectionsComplexFunctor K X
  let e := eqToIso (congrArg (fun S : Subobject (F.obj C.complex) =>
    (S : CochainComplex (ModuleCat K) ℤ)) (C.godementSectionsStep_eq N a).symm)
  have hi := weightedStepIso_inclusion W hW hb a
  have he := eq_arrow (mappedSubobject F (C.weight.step a)) (W a) (C.godementSectionsStep_eq N a).symm
  calc
   _ = (mappedSubobjectIso F (C.weight.step a)).inv ≫ e.hom ≫
       ((weightedStepIso W hW hb a).hom ≫ ((C.godementSectionsWeightedWithBound N).weighted.weightInclusion a).chainMap) := by
     dsimp only [stepIso,Iso.trans_hom,Iso.symm_hom]
     simp only [Category.assoc]
     rfl
   _ = (mappedSubobjectIso F (C.weight.step a)).inv ≫ (e.hom ≫ (W a).arrow) :=
     congrArg (fun m => (mappedSubobjectIso F (C.weight.step a)).inv ≫ e.hom ≫ m) hi
   _ = (mappedSubobjectIso F (C.weight.step a)).inv ≫ (mappedSubobject F (C.weight.step a)).arrow :=
     congrArg (fun m => (mappedSubobjectIso F (C.weight.step a)).inv ≫ m) he
   _ = _ := mappedSubobjectIso_inv_arrow F (C.weight.step a)

theorem stepIso_projection (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] (a : ℤ) :
    (stepIso C N a).hom ≫
      SpectralEOneCycleDictionary.projection (C.godementSectionsWeightedWithBound N).weighted a ≫
      (C.godementSectionsWeightGradedIso N a).hom =
    (nativeGodementSectionsComplexFunctor K X).map (C.weight.gradedProjection a) := by
  let D := C.godementTotalWithBound N
  let W := D.weight.moduleSectionsSteps
  let hW : Monotone W :=
    (mappedSubobject_monotone (moduleSectionsComplexFunctor (K := K) (X := X))).comp D.weight.monotone
  let hb := D.weight.moduleSectionsSteps_bounded
  let F := nativeGodementSectionsComplexFunctor K X
  let CW := (C.godementSectionsWeightedWithBound N).weighted
  let G := C.godementSectionsWeightGradedIso N a
  let e₁ := categoricalRangeWeightGradedIso W hW hb a
  let e₂ := subobjectQuotientIsoOfEq (W (a-1)) (W a)
    (mappedSubobject F (C.weight.step (a-1))) (mappedSubobject F (C.weight.step a))
    (C.godementSectionsStep_eq N (a-1)) (C.godementSectionsStep_eq N a)
    (hW (by omega)) (mappedSubobject_monotone F (C.weight.monotone (by omega)))
  let e₃ := C.weight.nativeGodementSectionsGradedIso a N
  let e := eqToIso (congrArg (fun S : Subobject (F.obj C.complex) =>
    (S : CochainComplex (ModuleCat K) ℤ)) (C.godementSectionsStep_eq N a))
  have h₁ : rangeWeightGradedProjection W hW hb a ≫ e₁.inv =
      cokernel.π (Subobject.ofLE (W (a-1)) (W a) (hW (by omega))) :=
    rangeWeightGradedProjection_iso_inv W hW hb a
  have h₂ : cokernel.π (Subobject.ofLE (W (a-1)) (W a) (hW (by omega))) ≫ e₂.hom =
      e.hom ≫ cokernel.π (Subobject.ofLE (mappedSubobject F (C.weight.step (a-1)))
        (mappedSubobject F (C.weight.step a)) (mappedSubobject_monotone F (C.weight.monotone (by omega)))) :=
    subobjectQuotientIsoOfEq_projection _ _ _ _ _ _ _ _
  have h₃ : cokernel.π (Subobject.ofLE (mappedSubobject F (C.weight.step (a-1)))
      (mappedSubobject F (C.weight.step a)) (mappedSubobject_monotone F (C.weight.monotone (by omega)))) ≫
      e₃.hom = (mappedSubobjectIso F (C.weight.step a)).hom ≫ F.map (C.weight.gradedProjection a) :=
    nativeGodementSectionsMappedSubquotientIso_projection K X
      (C.weight.step (a-1)) (C.weight.step a) (C.weight.monotone (by omega)) N
  have hG : rangeWeightGradedProjection W hW hb a ≫ G.hom =
      e.hom ≫ (mappedSubobjectIso F (C.weight.step a)).hom ≫ F.map (C.weight.gradedProjection a) := by
    calc
     _ = (rangeWeightGradedProjection W hW hb a ≫ e₁.inv) ≫ e₂.hom ≫ e₃.hom := by
       change _ ≫ (e₁.inv ≫ e₂.hom ≫ e₃.hom) = _
       simp only [Category.assoc]
     _ = (cokernel.π (Subobject.ofLE (W (a-1)) (W a) (hW (by omega))) ≫ e₂.hom) ≫ e₃.hom := by
       exact (congrArg (fun m => m ≫ e₂.hom ≫ e₃.hom) h₁).trans (Category.assoc _ _ _).symm
     _ = (e.hom ≫ cokernel.π (Subobject.ofLE (mappedSubobject F (C.weight.step (a-1)))
         (mappedSubobject F (C.weight.step a)) (mappedSubobject_monotone F (C.weight.monotone (by omega))))) ≫ e₃.hom :=
       congrArg (fun m => m ≫ e₃.hom) h₂
     _ = e.hom ≫ (cokernel.π (Subobject.ofLE (mappedSubobject F (C.weight.step (a-1)))
         (mappedSubobject F (C.weight.step a)) (mappedSubobject_monotone F (C.weight.monotone (by omega))))) ≫ e₃.hom :=
       Category.assoc _ _ _
     _ = _ := congrArg (fun m => e.hom ≫ m) h₃
  have hp : (weightedStepIso W hW hb a).hom ≫ SpectralEOneCycleDictionary.projection CW a =
      rangeWeightGradedProjection W hW hb a := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  let j := (mappedSubobjectIso F (C.weight.step a)).inv ≫ e.inv
  calc
   _ = j ≫ ((weightedStepIso W hW hb a).hom ≫ SpectralEOneCycleDictionary.projection CW a) ≫ G.hom := by
     change (j ≫ (weightedStepIso W hW hb a).hom) ≫ _ ≫ _ = _
     simp only [Category.assoc]
     rfl
   _ = j ≫ (rangeWeightGradedProjection W hW hb a ≫ G.hom) := by
     exact (congrArg (fun m => j ≫ m ≫ G.hom) hp).trans (Category.assoc _ _ _)
   _ = j ≫ (e.hom ≫ (mappedSubobjectIso F (C.weight.step a)).hom ≫ F.map (C.weight.gradedProjection a)) :=
     congrArg (fun m => j ≫ m) hG
   _ = _ := by
     dsimp only [j]
     simp only [Category.assoc,Iso.inv_hom_id_assoc]
     rfl

end CodexAIGC.GodementStepProjection
