import CodexAIGCComplexSmoothGammaAcyclic
import CodexAIGCComplexSmoothAugmentation
import CodexAIGCExtendToFunctorMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
namespace CodexAIGC.ComplexSmoothGlobalSections
open CodexAIGC.MixedHodge.ManifoldDifferentialForms
open CodexAIGC.MixedHodge.NativeModuleSheaves CodexAIGC.MixedHodge.NativeSheafCoefficients
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

local instance gamma_rightAdjoint : (nativeGlobalSections ℂ (TopCat.of M)).IsRightAdjoint := by
  dsimp only [nativeGlobalSections]
  infer_instance

local instance gamma_additive : (nativeGlobalSections ℂ (TopCat.of M)).Additive :=
  Functor.additive_of_preserves_binary_products _

def natGlobal : CochainComplex (ModuleCat ℂ) ℕ :=
  complexManifoldDeRhamComplex (M := (⊤ : Opens M)) I

def natMap : natGlobal (M := M) I ⟶
    ((nativeGlobalSections ℂ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).obj
      (ComplexSmoothAugmentation.sheafComplex (M := M) I) := by
  let K := ComplexSmoothAugmentation.sheafComplex (M := M) I
  let G := nativeGlobalSections ℂ (TopCat.of M)
  let W : ModuleSheaf ℂ (TopCat.of M) ⥤ ModuleCat ℂ :=
    sheafToPresheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℂ) ⋙
      (evaluation (Opens M)ᵒᵖ (ModuleCat ℂ)).obj (op ⊤)
  let s (p : ℕ) : (natGlobal I).X p ⟶ W.obj (K.X p) :=
    ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℂ)).unit.app
      (ComplexSmoothPresheafResolution.presheaf I p)).app (op ⊤)
  have hs (p : ℕ) : (natGlobal I).d p (p+1) ≫ s (p+1) = s p ≫ W.map (K.d p (p+1)) := by
    have h := (sheafificationAdjunction
      (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℂ)).unit.naturality
        (ComplexSmoothPresheafResolution.differential I p)
    have ht := NatTrans.congr_app h (op ⊤)
    simp only [Functor.id_map,Functor.comp_map,NatTrans.comp_app] at ht
    simp only [natGlobal,K,ComplexSmoothAugmentation.sheafComplex,CochainComplex.of_d,
      complexManifoldDeRhamComplex_d]
    exact ht
  let e := globalSectionsWholeIso (TopCat.of M) ℂ
  exact
    { f := fun p => s p ≫ e.inv.app (K.X p)
      comm' := by
        intro i j hij
        have hj : i+1=j := hij
        subst j
        have he := e.inv.naturality (K.d i (i+1))
        change (s i ≫ e.inv.app (K.X i)) ≫ G.map (K.d i (i+1)) =
          (natGlobal I).d i (i+1) ≫ (s (i+1) ≫ e.inv.app (K.X (i+1)))
        calc
          _ = s i ≫ (e.inv.app (K.X i) ≫ G.map (K.d i (i+1))) := Category.assoc _ _ _
          _ = s i ≫ (W.map (K.d i (i+1)) ≫ e.inv.app (K.X (i+1))) :=
            congrArg (fun t => s i ≫ t) he.symm
          _ = (s i ≫ W.map (K.d i (i+1))) ≫ e.inv.app (K.X (i+1)) := (Category.assoc _ _ _).symm
          _ = ((natGlobal I).d i (i+1) ≫ s (i+1)) ≫ e.inv.app (K.X (i+1)) :=
            congrArg (fun t => t ≫ e.inv.app (K.X (i+1))) (hs i).symm
          _ = _ := Category.assoc _ _ _ }

theorem natMap_f (p : ℕ) : (natMap (M := M) I).f p =
    (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℂ)).unit.app
      (ComplexSmoothPresheafResolution.presheaf I p)).app (op ⊤)) ≫
      (globalSectionsWholeIso (TopCat.of M) ℂ).inv.app
        ((ComplexSmoothAugmentation.sheafComplex I).X p) := rfl

theorem natMap_isIso : IsIso (natMap (M := M) I) := by
  haveI (p : ℕ) : IsIso ((natMap (M := M) I).f p) := by
    let P := ComplexSmoothPresheafResolution.presheaf (M := M) I p
    let J := Opens.grothendieckTopology (TopCat.of M)
    letI : IsIso ((sheafificationAdjunction J (ModuleCat ℂ)).unit.app P) :=
      isIso_toSheafify J (ComplexSmoothSheaf.isSheaf I p)
    rw [natMap_f]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

def extendedMap : (natGlobal (M := M) I).extend ComplexShape.embeddingUpNat ⟶
    ((nativeGlobalSections ℂ (TopCat.of M)).mapHomologicalComplex (.up ℤ)).obj
      ((ComplexSmoothAugmentation.sheafComplex (M := M) I).extend ComplexShape.embeddingUpNat) :=
  ExtendToFunctorMap.map (nativeGlobalSections ℂ (TopCat.of M))
    (ComplexSmoothAugmentation.sheafComplex I) ComplexShape.embeddingUpNat (natMap I)

theorem extendedMap_isIso : IsIso (extendedMap (M := M) I) := by
  letI : IsIso (natMap (M := M) I) := natMap_isIso I
  letI : IsIso (extendMap (natMap (M := M) I) ComplexShape.embeddingUpNat) :=
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℂ)).map_isIso (natMap I)
  dsimp only [extendedMap,ExtendToFunctorMap.map]
  infer_instance

end CodexAIGC.ComplexSmoothGlobalSections
