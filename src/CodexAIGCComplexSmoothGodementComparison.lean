import CodexAIGCComplexSmoothGlobalSections
import CodexAIGCNativeGodementSectionsBoundedFunctor
import CodexAIGCNativeCanonicalGodementAugmentationQuasiIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
namespace CodexAIGC.ComplexSmoothGodementComparison
open CodexAIGC.MixedHodge.NativeModuleSheaves CodexAIGC.MixedHodge.NativeSheafCoefficients
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

local instance gamma_rightAdjoint : (nativeGlobalSections ℂ (TopCat.of M)).IsRightAdjoint := by
  dsimp only [nativeGlobalSections]
  infer_instance

local instance gamma_additive : (nativeGlobalSections ℂ (TopCat.of M)).Additive :=
  Functor.additive_of_preserves_binary_products _

def plus : CochainComplex.Plus (ModuleSheaf ℂ (TopCat.of M)) :=
  ⟨(ComplexSmoothAugmentation.sheafComplex I).extend ComplexShape.embeddingUpNat,
    ⟨0,inferInstance⟩⟩

theorem terms_acyclic [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] (n : ℤ) :
    NativeGlobalSectionsAcyclic ℂ (TopCat.of M) ((plus (M := M) I).obj.X n) := by
  by_cases hn : 0 ≤ n
  · have he : ComplexShape.embeddingUpNat.f n.toNat = n := by
      change (n.toNat : ℤ) = n
      omega
    apply nativeGlobalSectionsAcyclic_of_iso ℂ (TopCat.of M)
      ((ComplexSmoothAugmentation.sheafComplex I).extendXIso ComplexShape.embeddingUpNat he).symm
    exact ComplexSmoothGammaAcyclic.globalSectionsAcyclic I n.toNat
  · apply nativeGlobalSectionsAcyclic_of_isZero
    exact (ComplexSmoothAugmentation.sheafComplex I).isZero_extend_X
      ComplexShape.embeddingUpNat n (by
        intro p hp
        change (p : ℤ) = n at hp
        omega)

def augmentationMap :
    ((nativeGlobalSections ℂ (TopCat.of M)).mapHomologicalComplex (.up ℤ)).obj
      (plus (M := M) I).obj ⟶
    ((nativeGodementSectionsBoundedFunctor ℂ (TopCat.of M)).obj (plus I)).complex :=
  ((nativeGlobalSections ℂ (TopCat.of M)).mapHomologicalComplex (.up ℤ)).map
    ((nativeBoundedGodementTotalAugmentation ℂ (TopCat.of M)).app (plus I)).hom

theorem augmentationMap_quasiIso [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] :
    QuasiIso (augmentationMap (M := M) I) := by
  letI : QuasiIso ((nativeBoundedGodementTotalAugmentation ℂ (TopCat.of M)).app
      (plus (M := M) I)).hom :=
    nativeBoundedGodementTotalAugmentation_quasiIso ℂ (TopCat.of M) (plus I)
  exact nativeGlobalSections_map_quasiIso_of_acyclic_terms ℂ (TopCat.of M)
    ((nativeBoundedGodementTotalAugmentation ℂ (TopCat.of M)).app (plus I))
    (terms_acyclic I) (nativeBoundedGodementTotalTerm_acyclic ℂ (TopCat.of M) (plus I))

def map : (ComplexSmoothGlobalSections.natGlobal (M := M) I).extend ComplexShape.embeddingUpNat ⟶
    ((nativeGodementSectionsBoundedFunctor ℂ (TopCat.of M)).obj (plus I)).complex :=
  ComplexSmoothGlobalSections.extendedMap I ≫ augmentationMap I

theorem map_quasiIso [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] :
    QuasiIso (map (M := M) I) := by
  letI : IsIso (ComplexSmoothGlobalSections.extendedMap (M := M) I) :=
    ComplexSmoothGlobalSections.extendedMap_isIso I
  letI : QuasiIso (augmentationMap (M := M) I) := augmentationMap_quasiIso I
  dsimp only [map]
  infer_instance

theorem map_f (p : ℕ) : (map (M := M) I).f p =
    ((ComplexSmoothGlobalSections.natGlobal I).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
      (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℂ)).unit.app
        (ComplexSmoothPresheafResolution.presheaf I p)).app (op ⊤)) ≫
      (globalSectionsWholeIso (TopCat.of M) ℂ).inv.app
        ((ComplexSmoothAugmentation.sheafComplex I).X p) ≫
      (nativeGlobalSections ℂ (TopCat.of M)).map
        (((ComplexSmoothAugmentation.sheafComplex I).extendXIso ComplexShape.embeddingUpNat rfl).inv ≫
          ((nativeBoundedGodementTotalAugmentation ℂ (TopCat.of M)).app (plus I)).hom.f p) := by
  let G := nativeGlobalSections ℂ (TopCat.of M)
  let K := ComplexSmoothAugmentation.sheafComplex (M := M) I
  let a := ComplexSmoothGlobalSections.natMap (M := M) I
  let aug := ((nativeBoundedGodementTotalAugmentation ℂ (TopCat.of M)).app (plus I)).hom
  have hw := ExtendToFunctorMap.map_f G K ComplexShape.embeddingUpNat a p
  have h := congrArg (fun t => t ≫ G.map (aug.f p)) hw
  change (ExtendToFunctorMap.map G K ComplexShape.embeddingUpNat a).f p ≫ G.map (aug.f p) = _
  exact h.trans (by simp only [a,G,K,aug,ComplexSmoothGlobalSections.natMap_f,Category.assoc,
    CategoryTheory.Functor.map_comp])

end CodexAIGC.ComplexSmoothGodementComparison
