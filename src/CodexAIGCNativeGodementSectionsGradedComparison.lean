import CodexAIGCNativeGodementSectionsSubquotients
import CodexAIGCNativeSheafFilteredComplexData

/-! Prepared, unverified: actual selected mapped-subobject representatives
and actual source grades are compared using only local cokernel exactness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex ExactFunctorFiltrations
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance nativeGodementSectionsComplexFunctor_preservesMonomorphisms :
    (nativeGodementSectionsComplexFunctor R X).PreservesMonomorphisms := by
  unfold nativeGodementSectionsComplexFunctor
  infer_instance

def nativeGodementSectionsMappedSubquotientIso
    {K : CochainComplex (ModuleSheaf R X) ℤ}
    (P Q : Subobject K) (h : P ≤ Q) (d : ℤ) [K.IsStrictlyGE d] :
    cokernel (Subobject.ofLE
      (mappedSubobject (nativeGodementSectionsComplexFunctor R X) P)
      (mappedSubobject (nativeGodementSectionsComplexFunctor R X) Q)
      (mappedSubobject_monotone _ h)) ≅
    (nativeGodementSectionsComplexFunctor R X).obj
      (cokernel (Subobject.ofLE P Q h)) :=
  cokernel.mapIso _ ((nativeGodementSectionsComplexFunctor R X).map (Subobject.ofLE P Q h))
    (mappedSubobjectIso _ P) (mappedSubobjectIso _ Q)
    (by rw [mappedSubobject_inclusion (nativeGodementSectionsComplexFunctor R X) P Q h];
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]) ≪≫
    nativeGodementSectionsSubquotientIso R X P Q h d

@[reassoc]
lemma nativeGodementSectionsMappedSubquotientIso_projection
    {K : CochainComplex (ModuleSheaf R X) ℤ}
    (P Q : Subobject K) (h : P ≤ Q) (d : ℤ) [K.IsStrictlyGE d] :
    cokernel.π (Subobject.ofLE
        (mappedSubobject (nativeGodementSectionsComplexFunctor R X) P)
        (mappedSubobject (nativeGodementSectionsComplexFunctor R X) Q)
        (mappedSubobject_monotone _ h)) ≫
      (nativeGodementSectionsMappedSubquotientIso R X P Q h d).hom =
    (mappedSubobjectIso (nativeGodementSectionsComplexFunctor R X) Q).hom ≫
      (nativeGodementSectionsComplexFunctor R X).map (cokernel.π (Subobject.ofLE P Q h)) := by
  simp [nativeGodementSectionsMappedSubquotientIso, Category.assoc,
    nativeGodementSectionsSubquotientIso_projection]

lemma nativeKernelComplex_isStrictlyGE
    {K L : CochainComplex (ModuleSheaf R X) ℤ} (f : K ⟶ L)
    (d : ℤ) [K.IsStrictlyGE d] :
    CochainComplex.IsStrictlyGE (kernel f) d := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact IsZero.of_mono ((kernel.ι f).f i)
    (CochainComplex.isZero_of_isStrictlyGE K d i hi)

end CodexAIGC.MixedHodge.NativeModuleSheaves

namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits ExactFunctorFiltrations NativeModuleSheaves
variable {R : Type} [CommRing R] {X : TopCat}

def Increasing.nativeGodementSectionsGradedIso
    {K : Complex R X} (W : Increasing R X K) (a d : ℤ) [K.IsStrictlyGE d] :
    cokernel (Subobject.ofLE
      (mappedSubobject (nativeGodementSectionsComplexFunctor R X) (W.step (a-1)))
      (mappedSubobject (nativeGodementSectionsComplexFunctor R X) (W.step a))
      (mappedSubobject_monotone _ (W.monotone (by omega)))) ≅
    (nativeGodementSectionsComplexFunctor R X).obj (W.graded a) :=
  nativeGodementSectionsMappedSubquotientIso R X (W.step (a-1)) (W.step a)
    (W.monotone (by omega)) d

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData