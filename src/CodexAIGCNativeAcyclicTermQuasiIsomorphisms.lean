import CodexAIGCNativeAcyclicComplexGlobalSections
import CodexAIGCNativeDerivedGlobalSectionsBiproducts
import CodexAIGCLeftExactAcyclicConeMap
import CodexAIGCNativeHypercohomologySourceCone

/-! Prepared, unverified: genuine Γ preservation of a bounded-below QI
between complexes of actually Γ-acyclic terms. The raw cone argument uses
only finite biproducts, never exactness of arbitrary sheaf products. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGlobalSections_map_quasiIso_of_acyclic_terms
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) [QuasiIso f.hom]
    (hK : ∀ i, NativeGlobalSectionsAcyclic R X (K.obj.X i))
    (hL : ∀ i, NativeGlobalSectionsAcyclic R X (L.obj.X i)) :
    QuasiIso (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map f.hom) := by
  let C := nativeBoundedMappingCone R X f
  let N := nativePlusLowerBound R X C
  letI : C.obj.IsStrictlyGE N := inferInstance
  have hc : C.obj.Acyclic :=
    (AcyclicResolution.mappingCone_acyclic_iff_quasiIso f.hom).mpr inferInstance
  have ht : ∀ i, NativeGlobalSectionsAcyclic R X (C.obj.X i) := by
    intro i
    apply nativeGlobalSectionsAcyclic_of_iso R X
      (HomologicalComplex.homotopyCofiber.XIsoBiprod f.hom i (i+1) rfl).symm
    exact nativeGlobalSectionsAcyclic_biprod R X _ _ (hK (i+1)) (hL i)
  exact AcyclicResolution.mapped_quasiIso_of_mapped_cone_acyclic
    (nativeGlobalSections R X) f.hom
    (nativeGlobalSections_map_acyclic R X C.obj hc N ht)

end CodexAIGC.MixedHodge.NativeModuleSheaves
