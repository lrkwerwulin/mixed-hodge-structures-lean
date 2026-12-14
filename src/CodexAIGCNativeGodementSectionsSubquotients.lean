import CodexAIGCNativeGodementSectionsLocalExactness
import CodexAIGCExactFunctorSubobjectMap

/-! Prepared, unverified: actual bounded source subobjects supply the
kernel of the inclusion/cokernel SES used for Γ-total graded comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGodementSectionsComplexFunctor :=
  nativeGodementTotalComplexFunctor R X ⋙
    (nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)

lemma nativeSubcomplex_isStrictlyGE
    {K : CochainComplex (ModuleSheaf R X) ℤ} (P : Subobject K)
    (d : ℤ) [K.IsStrictlyGE d] :
    CochainComplex.IsStrictlyGE (P : CochainComplex (ModuleSheaf R X) ℤ) d := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact IsZero.of_mono (P.arrow.f i)
    (CochainComplex.isZero_of_isStrictlyGE K d i hi)

def nativeSubobjectQuotientSequence
    {K : CochainComplex (ModuleSheaf R X) ℤ}
    (P Q : Subobject K) (h : P ≤ Q) :
    ShortComplex (CochainComplex (ModuleSheaf R X) ℤ) :=
  ShortComplex.mk (Subobject.ofLE P Q h) (cokernel.π (Subobject.ofLE P Q h))
    (cokernel.condition _)

lemma nativeSubobjectQuotientSequence_shortExact
    {K : CochainComplex (ModuleSheaf R X) ℤ}
    (P Q : Subobject K) (h : P ≤ Q) :
    (nativeSubobjectQuotientSequence R X P Q h).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  · change Mono (Subobject.ofLE P Q h)
    infer_instance
  · change Epi (cokernel.π (Subobject.ofLE P Q h))
    infer_instance

def nativeGodementSectionsSubquotientIso
    {K : CochainComplex (ModuleSheaf R X) ℤ}
    (P Q : Subobject K) (h : P ≤ Q) (d : ℤ) [K.IsStrictlyGE d] :
    cokernel ((nativeGodementSectionsComplexFunctor R X).map (Subobject.ofLE P Q h)) ≅
      (nativeGodementSectionsComplexFunctor R X).obj
        (cokernel (Subobject.ofLE P Q h)) := by
  letI : CochainComplex.IsStrictlyGE
      (nativeSubobjectQuotientSequence R X P Q h).X₁ d := by
    change CochainComplex.IsStrictlyGE (P : CochainComplex (ModuleSheaf R X) ℤ) d
    exact nativeSubcomplex_isStrictlyGE R X P d
  exact nativeGodementSectionsCokernelIso R X
    (nativeSubobjectQuotientSequence R X P Q h)
    (nativeSubobjectQuotientSequence_shortExact R X P Q h) d

@[reassoc]
lemma nativeGodementSectionsSubquotientIso_projection
    {K : CochainComplex (ModuleSheaf R X) ℤ}
    (P Q : Subobject K) (h : P ≤ Q) (d : ℤ) [K.IsStrictlyGE d] :
    cokernel.π ((nativeGodementSectionsComplexFunctor R X).map (Subobject.ofLE P Q h)) ≫
      (nativeGodementSectionsSubquotientIso R X P Q h d).hom =
    (nativeGodementSectionsComplexFunctor R X).map (cokernel.π (Subobject.ofLE P Q h)) := by
  letI : CochainComplex.IsStrictlyGE
      (nativeSubobjectQuotientSequence R X P Q h).X₁ d := by
    change CochainComplex.IsStrictlyGE (P : CochainComplex (ModuleSheaf R X) ℤ) d
    exact nativeSubcomplex_isStrictlyGE R X P d
  exact nativeGodementSectionsCokernelIso_projection R X
    (nativeSubobjectQuotientSequence R X P Q h)
    (nativeSubobjectQuotientSequence_shortExact R X P Q h) d

end CodexAIGC.MixedHodge.NativeModuleSheaves