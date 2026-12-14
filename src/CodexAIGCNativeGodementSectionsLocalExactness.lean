import CodexAIGCNativeGlobalSectionsLocalCokernel
import CodexAIGCNativeGodementTotalTermAcyclicity
import CodexAIGCNativeGodementTotalExactFunctor
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Prepared, unverified: Γ is exact on each actual total Godement short
exact sequence whose original kernel complex is bounded below. This is
local to the sequence, not a global exactness instance for Γ. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGodementTotalComplexFunctor :
    CochainComplex (ModuleSheaf R X) ℤ ⥤ CochainComplex (ModuleSheaf R X) ℤ where
  obj K := (NativeGodement.totalResolutionFunctor R X).obj K
  map f := (NativeGodement.totalResolutionFunctor R X).map f
  map_id K := (NativeGodement.totalResolutionFunctor R X).map_id K
  map_comp f g := (NativeGodement.totalResolutionFunctor R X).map_comp f g

instance nativeGodementTotalComplexFunctor_additive :
    (nativeGodementTotalComplexFunctor R X).Additive where
  map_add := by
    intro K L f g
    exact (NativeGodement.totalResolutionFunctor R X).map_add

instance nativeGodementTotalComplexFunctor_preservesHomology :
    (nativeGodementTotalComplexFunctor R X).PreservesHomology :=
  NativeGodement.totalResolutionFunctor_preservesHomology R X
lemma nativeGodementSections_shortExact
    (S : ShortComplex (CochainComplex (ModuleSheaf R X) ℤ))
    (hS : S.ShortExact) (d : ℤ) [S.X₁.IsStrictlyGE d] :
    ((S.map (nativeGodementTotalComplexFunctor R X)).map
      ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let T := (S.map (nativeGodementTotalComplexFunctor R X)).map
    (HomologicalComplex.eval (ModuleSheaf R X) (.up ℤ) n)
  have hmap : ∀ U : ShortComplex (CochainComplex (ModuleSheaf R X) ℤ),
      U.ShortExact → (U.map (nativeGodementTotalComplexFunctor R X)).ShortExact :=
    ((nativeGodementTotalComplexFunctor R X).exact_tfae.out 2 0).mp
      (inferInstance : (nativeGodementTotalComplexFunctor R X).PreservesHomology)
  have hU := hmap S hS
  letI : Mono (S.map (nativeGodementTotalComplexFunctor R X)).f := hU.mono_f
  letI : Epi (S.map (nativeGodementTotalComplexFunctor R X)).g := hU.epi_g
  have hT : T.ShortExact := ShortComplex.ShortExact.mk'
    (hU.exact.map (HomologicalComplex.eval (ModuleSheaf R X) (.up ℤ) n))
    (by change Mono ((S.map (nativeGodementTotalComplexFunctor R X)).f.f n); infer_instance)
    (by change Epi ((S.map (nativeGodementTotalComplexFunctor R X)).g.f n); infer_instance)
  change (T.map (nativeGlobalSections R X)).ShortExact
  exact nativeGlobalSections_shortExact_of_acyclic_kernel R X T hT
    (nativeGodementTotalTerm_acyclic R X S.X₁ d n)

def nativeGodementSectionsCokernelIso
    (S : ShortComplex (CochainComplex (ModuleSheaf R X) ℤ))
    (hS : S.ShortExact) (d : ℤ) [S.X₁.IsStrictlyGE d] :
    cokernel (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      ((nativeGodementTotalComplexFunctor R X).map S.f)) ≅
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj
      ((nativeGodementTotalComplexFunctor R X).obj S.X₃) :=
  (cokernelIsCokernel (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
    ((nativeGodementTotalComplexFunctor R X).map S.f))).coconePointUniqueUpToIso
    (nativeGodementSections_shortExact R X S hS d).gIsCokernel

@[reassoc]
lemma nativeGodementSectionsCokernelIso_projection
    (S : ShortComplex (CochainComplex (ModuleSheaf R X) ℤ))
    (hS : S.ShortExact) (d : ℤ) [S.X₁.IsStrictlyGE d] :
    cokernel.π (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        ((nativeGodementTotalComplexFunctor R X).map S.f)) ≫
      (nativeGodementSectionsCokernelIso R X S hS d).hom =
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      ((nativeGodementTotalComplexFunctor R X).map S.g) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      ((nativeGodementTotalComplexFunctor R X).map S.f)))
    (nativeGodementSections_shortExact R X S hS d).gIsCokernel WalkingParallelPair.one

end CodexAIGC.MixedHodge.NativeModuleSheaves