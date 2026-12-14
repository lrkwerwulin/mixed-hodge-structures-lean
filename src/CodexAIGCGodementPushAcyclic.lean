import CodexAIGCNativeGodementObjectComputation
import CodexAIGCNativeGlobalSectionsScalarComparison
import CodexAIGCSheafPullbackStalk
import Mathlib.Topology.Sheaves.Abelian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.GodementPushAcyclic
open CodexAIGC.MixedHodge.NativeGodement CodexAIGC.MixedHodge.NativeModuleSheaves
  CodexAIGC.MixedHodge.NativeSheafCoefficients
variable (R : Type) [CommRing R] {S T : TopCat.{0}} (f : S ⟶ T)

instance global_isRightAdjoint (X : TopCat.{0}) : (nativeGlobalSections R X).IsRightAdjoint := by
  dsimp only [nativeGlobalSections]
  infer_instance

instance global_additive (X : TopCat.{0}) : (nativeGlobalSections R X).Additive :=
  Functor.additive_of_preserves_binary_products _

def push : SheafCategory R S ⥤ SheafCategory R T :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} R) f

instance pullback_preservesMonomorphisms :
    (TopCat.Sheaf.pullback (ModuleCat.{0} R) f).PreservesMonomorphisms := by
  letI : PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} R) f) := by
    dsimp only [TopCat.Sheaf.pullback]
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  infer_instance

instance push_isRightAdjoint : (push R f).IsRightAdjoint :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f).isRightAdjoint

instance push_additive : (push R f).Additive :=
  Functor.additive_of_preserves_binary_products _

instance push_preservesInjectiveObjects : (push R f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f)

theorem family_map_app_epi {A B : ModuleFamily R S} (g : A ⟶ B) [Epi g]
    (U : (Opens S)ᵒᵖ) : Epi (((familySkyscraperFunctor R S).map g).hom.app U) := by
  let H := openSectionsFunctor R S U
  let p := fun x => (familyPointFunctor R S x).map g
  letI (x : S) : Epi (H.map (p x)) :=
    skyscraper_map_app_epi R S x (g.app (Discrete.mk x)) U
  letI : Epi (H.map (Limits.Pi.map p)) := mapPiMap_epi_of_components R H p
  have h := congrArg (fun u => H.map u) (familySkyscraper_map_product_square R S g)
  simp only [CategoryTheory.Functor.map_comp] at h
  have hi : Epi (H.map ((familySkyscraperFunctor R S).map g) ≫
      H.map (piObjIso (familyPointFunctor R S) B).hom) := by
    rw [h]
    infer_instance
  letI := hi
  exact (epi_comp_iff_of_isIso _ (H.map (piObjIso (familyPointFunctor R S) B).hom)).mp hi

def family : ModuleFamily R S ⥤ SheafCategory R T :=
  familySkyscraperFunctor R S ⋙ push R f

instance family_isRightAdjoint : (family R f).IsRightAdjoint := by
  dsimp only [family]
  infer_instance

instance family_additive : (family R f).Additive :=
  Functor.additive_of_preserves_binary_products _

instance family_preservesInjectiveObjects : (family R f).PreservesInjectiveObjects := by
  dsimp only [family]
  infer_instance

instance family_preservesEpimorphisms : (family R f).PreservesEpimorphisms where
  preserves g hg := by
    letI := hg
    apply (TopCat.Sheaf.forget (ModuleCat.{0} R) T).epi_of_epi_map
    apply (NatTrans.epi_iff_epi_app _).mpr
    intro U
    exact family_map_app_epi R g (op (Opens.comap f.hom U.unop))

instance family_preservesHomology : (family R f).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

def globalIso : push R f ⋙ nativeGlobalSections R T ≅ nativeGlobalSections R S :=
  Functor.isoWhiskerLeft (push R f) (globalSectionsWholeIso T R) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl) ≪≫
    (globalSectionsWholeIso S R).symm

def familyGlobalIso : family R f ⋙ nativeGlobalSections R T ≅
    familySkyscraperFunctor R S ⋙ nativeGlobalSections R S :=
  Functor.isoWhiskerLeft (familySkyscraperFunctor R S) (globalIso R f)

instance family_global_additive :
    (family R f ⋙ nativeGlobalSections R T).Additive := by
  letI : PreservesFiniteLimits (familySkyscraperFunctor R S ⋙ nativeGlobalSections R S) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  letI := preservesFiniteLimits_of_natIso (familyGlobalIso R f).symm
  exact Functor.additive_of_preserves_binary_products _

instance family_global_preservesHomology :
    (family R f ⋙ nativeGlobalSections R T).PreservesHomology := by
  letI : PreservesFiniteLimits (familySkyscraperFunctor R S ⋙ nativeGlobalSections R S) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  letI : PreservesFiniteColimits (familySkyscraperFunctor R S ⋙ nativeGlobalSections R S) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  letI := preservesFiniteLimits_of_natIso (familyGlobalIso R f).symm
  letI := preservesFiniteColimits_of_natIso (familyGlobalIso R f).symm
  infer_instance

theorem higher_family_zero (A : ModuleFamily R S) (n : ℕ) :
    IsZero ((nativeDerivedGlobalSections R T (n+1)).obj ((family R f).obj A)) := by
  letI : (nativeGlobalSections R T).Additive := Functor.additive_of_preserves_binary_products _
  exact CodexAIGC.MixedHodge.AcyclicResolution.higherDerived_image_zero
    (family R f) (nativeGlobalSections R T) A n

theorem higher_degreeZero_zero (A : SheafCategory R S) (n : ℕ) :
    IsZero ((nativeDerivedGlobalSections R T (n+1)).obj
      ((push R f).obj ((degreeZeroFunctor R S).obj A))) :=
  (higher_family_zero R f ((allStalksFunctor R S).obj A) n).of_iso
    (((nativeDerivedGlobalSections R T (n+1)).mapIso
      ((push R f).mapIso ((familyDegreeZeroIso R S).app A))).symm)

theorem higher_resolutionTerm_zero (A : SheafCategory R S) (j n : ℕ) :
    IsZero ((nativeDerivedGlobalSections R T (n+1)).obj
      ((push R f).obj (((resolutionFunctor R S).obj A).X j))) :=
  higher_degreeZero_zero R f ((quotientIterFunctor R S j).obj A) n

theorem objectTerm_acyclic (A : SheafCategory R S) (i : ℤ) :
    NativeGlobalSectionsAcyclic R T
      ((push R f).obj ((nativeGodementObjectBoundedComplex R S A).obj.X i)) := by
  let E := (resolutionFunctor R S).obj A
  by_cases hi : 0 ≤ i
  · have he : ComplexShape.embeddingUpNat.f (Int.toNat i) = i := by
      simpa using Int.toNat_of_nonneg hi
    apply nativeGlobalSectionsAcyclic_of_iso R T
      ((push R f).mapIso (E.extendXIso ComplexShape.embeddingUpNat he)).symm
    intro n
    exact higher_resolutionTerm_zero R f A (Int.toNat i) n
  · apply nativeGlobalSectionsAcyclic_of_isZero
    exact (push R f).map_isZero (E.isZero_extend_X ComplexShape.embeddingUpNat i (by
      intro j hj
      change (j : ℤ) = i at hj
      omega))

end CodexAIGC.GodementPushAcyclic
