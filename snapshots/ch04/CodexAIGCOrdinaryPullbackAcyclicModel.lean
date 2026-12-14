import CodexAIGCOrdinaryPullbackInjectiveModels
import CodexAIGCNativeAcyclicReplacementComputationSquare
import CodexAIGCDirectImageComposition
import CodexAIGCPetersSteenbrinkCh04CanonicalDirectImage

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable (R : Type) [CommRing R] {S T : TopCat}

/-- Compute ordinary cohomology using a bounded-below replacement of the
constant complex whose individual terms are acyclic for global sections. -/
def ordinaryAcyclicModelIso (J : CochainComplex.Plus (ModuleSheaf R S))
    (b : constantPlus R S ⟶ J) [QuasiIso b.hom]
    (hJ : ∀ i, NativeGlobalSectionsAcyclic R S (J.obj.X i)) (n : ℤ) :
    letI := nativeGlobalSectionsZeroCh04 R S
    ordinaryCohomology R S n ≅
      (((nativeGlobalSections R S).mapHomologicalComplex (.up ℤ)).obj J.obj).homology n := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R S)
  letI : IsIso (W.Q.map b) := Localization.inverts W.Q W b
    (show QuasiIso b.hom from inferInstance)
  exact (nativeHypercohomologyFunctor R S n).mapIso (asIso (W.Q.map b)) ≪≫
    nativeAcyclicHypercohomologyComputedIso R S J hJ n

/-- The normalized ordinary pullback can be computed on an injective
source replacement and an acyclic target replacement. -/
theorem ordinaryPullback_acyclicModel (f : S ⟶ T)
    (I : CochainComplex.Plus (ModuleSheaf R T)) (J : CochainComplex.Plus (ModuleSheaf R S))
    [I.obj.IsKInjective]
    (a : constantPlus R T ⟶ I) (b : constantPlus R S ⟶ J)
    [QuasiIso a.hom] [QuasiIso b.hom]
    (hJ : ∀ i, NativeGlobalSectionsAcyclic R S (J.obj.X i))
    (u : I.obj ⟶ directImageComplex R f J.obj)
    (h : a.hom ≫ u =
      Classical.choose (exists_constantDirectImageComplex R f) ≫ directImageComplexMap R f b.hom)
    (n : ℤ) :
    ordinaryContinuousPullback R f n ≫ (ordinaryAcyclicModelIso R J b hJ n).hom =
      (nativeHypercohomologyAnyReplacementIso R T (constantPlus R T) I.obj a.hom n).hom ≫
        homologyMap (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map u) n ≫
        homologyMap (globalPushforwardComplexIso R f J.obj).hom n := by
  let N := nativePlusLowerBound R S J - 1
  let L : CochainComplex.Plus (ModuleSheaf R S) :=
    ⟨nativePlusInjectiveComplex R S J, ⟨N, inferInstance⟩⟩
  let t : J ⟶ L := ⟨injectiveAugmentation R S J⟩
  let bL := b ≫ t
  let uL := u ≫ directImageComplexMap R f t.hom
  letI : QuasiIso t.hom := by
    change QuasiIso (nativeComplexInjectiveReplacementι R S J.obj (nativePlusLowerBound R S J))
    infer_instance
  letI : QuasiIso bL.hom := by change QuasiIso (b.hom ≫ t.hom); infer_instance
  letI (i : ℤ) : Injective (L.obj.X i) :=
    nativeComplexInjectiveReplacement_degree_injective R S J.obj (nativePlusLowerBound R S J) i
  letI : L.obj.IsKInjective := by
    change (nativePlusInjectiveComplex R S J).IsKInjective
    infer_instance
  have hu : a.hom ≫ uL =
      Classical.choose (exists_constantDirectImageComplex R f) ≫
        directImageComplexMap R f bL.hom := by
    change a.hom ≫ (u ≫ directImageComplexMap R f t.hom) =
      Classical.choose (exists_constantDirectImageComplex R f) ≫
        directImageComplexMap R f (b.hom ≫ t.hom)
    rw [← Category.assoc, h, Category.assoc, ← CodexAIGC.DirectImageComposition.map_comp]
  let GS := (nativeGlobalSections R S).mapHomologicalComplex (.up ℤ)
  let GT := (nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)
  let z := homologyMap (GS.map t.hom) n
  letI : QuasiIso (GS.map t.hom) :=
    nativeGlobalSectionsReplacementArrow_quasiIso R S J hJ
  let e := ordinaryAcyclicModelIso R J b hJ n
  let eL := nativeHypercohomologyAnyReplacementIso R S (constantPlus R S) L.obj bL.hom n
  have ht : e.hom ≫ z = eL.hom := by
    have h₁ := nativeAcyclicHypercohomologyComputedIso_anyReplacement R S J hJ L.obj t.hom n
    have h₂ := nativeHypercohomologyAnyReplacementIso_naturality R S b L.obj L.obj
      bL.hom t.hom (𝟙 L.obj) (by simp [bL]) n
    change (nativeHypercohomologyFunctor R S n).map
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R S)).Q.map b) ≫
        (nativeAcyclicHypercohomologyComputedIso R S J hJ n).hom ≫ z = eL.hom
    rw [h₁]
    change _ = eL.hom ≫ homologyMap (GS.map (𝟙 L.obj)) n at h₂
    rw [GS.map_id, homologyMap_id, Category.comp_id] at h₂
    exact h₂
  letI : IsIso z := by dsimp only [z]; infer_instance
  have hn := congrArg (fun v => homologyMap v n)
    (CodexAIGC.DirectImageComposition.globalIso_naturality R f t.hom)
  simp only [homologyMap_comp] at hn
  have hm := ordinaryPullback_injectiveModels R f I L a bL uL hu n
  apply (cancel_mono z).mp
  simp only [Category.assoc]
  change ordinaryContinuousPullback R f n ≫ e.hom ≫ z = _
  rw [ht, hm]
  simp only [uL, Functor.map_comp, homologyMap_comp, Category.assoc]
  rw [hn]

#print axioms ordinaryAcyclicModelIso
#print axioms ordinaryPullback_acyclicModel

end CodexAIGC.ProperBaseChange
