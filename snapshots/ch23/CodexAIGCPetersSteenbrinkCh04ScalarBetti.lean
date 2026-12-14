import CodexAIGCPetersSteenbrinkCh04ConstantSheafMaps
import CodexAIGCNativeSheafComparisonHypercohomologyMate
import CodexAIGCFieldCoefficientHodgeComplex
import CodexAIGCSingleDegreeChainMap

/-! The canonical scalar comparison on ordinary constant-sheaf cohomology. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

theorem exists_constantCoefficient {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :
    ∃! u : constantSheaf R T ⟶ (restrict T f).obj (constantSheaf S T),
      ∀ (V : Opens T) (a : R),
        (u.hom.app (op V)).hom (((constantSectionUnit R T).app (op V)).hom a) =
          (((constantSectionUnit S T).app (op V)).hom (f a)) := by
  let P : ModuleSheaf R T := (restrict T f).obj (constantSheaf S T)
  let v : (Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R) ⟶ P.obj :=
    { app := fun V => ModuleCat.ofHom (X := ModuleCat.of R R) (Y := P.obj.obj V)
        { toFun := fun a => ((constantSectionUnit S T).app V).hom (f a)
          map_add' := by
            intro a b
            rw [f.map_add, map_add]
          map_smul' := by
            intro r a
            change ((constantSectionUnit S T).app V).hom (f (r*a)) =
              f r • ((constantSectionUnit S T).app V).hom (f a)
            rw [f.map_mul, ← smul_eq_mul, map_smul] }
      naturality := by
        intro V W g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        exact ConcreteCategory.congr_hom ((constantSectionUnit S T).naturality g) (f a) }
  let E := (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).homEquiv
    ((Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R)) P
  refine ⟨E.symm v, ?_, ?_⟩
  · intro V a
    have h := E.apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) a
  · intro u hu
    apply E.injective
    rw [E.apply_symm_apply]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact hu V.unop a

def constantCoefficient {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :=
  Classical.choose (exists_constantCoefficient T f)

theorem exists_constantCoefficientComplex {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :
    ∃! u : constantComplex R T ⟶ (restrictComplex T f).obj (constantComplex S T),
      u.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
          constantCoefficient T f ≫
          (restrict T f).map
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf S T)).inv := by
  let F : ModuleSheaf S T ⥤ ModuleSheaf R T := restrict T f
  let C : CochainComplex (ModuleSheaf R T) ℤ := (restrictComplex T f).obj (constantComplex S T)
  letI : CochainComplex.IsStrictlyLE C 0 := by
    refine (CochainComplex.isStrictlyLE_iff C 0).2 ?_
    intro i hi
    exact F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
      (constantSheaf S T) i (by omega))
  exact CodexAIGC.SingleDegreeChainMap.exists_map (constantSheaf R T) C
    ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
      constantCoefficient T f ≫
        F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf S T)).inv)

def constantCoefficientComplex {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :=
  Classical.choose (exists_constantCoefficientComplex T f)

def ordinaryCoefficientComparison {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) (hf : f.Flat) (k : ℤ) :
    (ModuleCat.extendScalars f).obj (ordinaryCohomology R T k) ⟶ ordinaryCohomology S T k :=
  sourceLinearSheafHypercohomologyMate T f hf
    (.direct ⟨constantCoefficientComplex T f⟩) k

def ordinaryComplexification (T : TopCat) (k : ℤ) :
    ℂ ⊗[ℚ] (ordinaryCohomology ℚ T k) →ₗ[ℂ] ordinaryCohomology ℂ T k :=
  ((ordinaryCoefficientComparison T (algebraMap ℚ ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)) k).hom).comp
      (NativeScalarExtension.tensorEquiv (S := ℂ) (ordinaryCohomology ℚ T k)).symm.toLinearMap

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
