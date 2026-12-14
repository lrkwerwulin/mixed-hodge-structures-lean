import CodexAIGCDirectImageConstantReplacement
import CodexAIGCNativeAcyclicReplacementComputationSquare
import CodexAIGCNativeStrictReplacementComparison

/-! A common actual injective replacement computes the existing ordinary
continuous pullback on any genuine acyclic constant-sheaf resolutions.
The comparison is fixed by the given augmentation and cochain map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.RingAcyclicDirectImageComputation
open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeSheafCoefficients
variable (R : Type) [CommRing R]

local instance (T : TopCat.{0}) : (nativeGlobalSections R T).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology T) (ModuleCat.{0} R)).Additive :=
    Functor.additive_of_preserves_binary_products _
  infer_instance

/-- The actual constant augmentation followed by acyclic sections computation. -/
def computation (T : TopCat.{0}) (K : CochainComplex.Plus (ModuleSheaf R T))
    (hK : ∀ i, NativeGlobalSectionsAcyclic R T (K.obj.X i))
    (a : constantPlus R T ⟶ K) (n : ℤ) :
    ordinaryCohomology R T n ⟶
      (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).obj K.obj).homology n :=
  (hypercohomologyComparisonFunctor T R n).map a ≫
    (nativeAcyclicHypercohomologyComputedIso R T K hK n).hom

theorem computation_anyReplacement (T : TopCat.{0})
    (K : CochainComplex.Plus (ModuleSheaf R T))
    (hK : ∀ i, NativeGlobalSectionsAcyclic R T (K.obj.X i))
    (a : constantPlus R T ⟶ K) [QuasiIso a.hom]
    (J : CochainComplex (ModuleSheaf R T) ℤ) [J.IsKInjective]
    (r : K.obj ⟶ J) [QuasiIso r] (n : ℤ) :
    (nativeHypercohomologyAnyReplacementIso R T (constantPlus R T) J (a.hom ≫ r) n).hom =
      computation R T K hK a n ≫
        homologyMap (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map r) n := by
  have hn := nativeHypercohomologyAnyReplacementIso_naturality R T a J J
    (a.hom ≫ r) r (𝟙 J) (by simp) n
  simp only [CategoryTheory.Functor.map_id, homologyMap_id, Category.comp_id] at hn
  rw [← nativeAcyclicHypercohomologyComputedIso_anyReplacement R T K hK J r n] at hn
  simpa only [computation, hypercohomologyComparisonFunctor, Functor.comp_map, Category.assoc] using hn.symm

/-- This formula is for the existing derived-direct-image definition of pullback. -/
theorem ordinary_pullback (X Y : TopCat.{0}) (f : X ⟶ Y)
    (KX : CochainComplex.Plus (ModuleSheaf R X))
    (KY : CochainComplex.Plus (ModuleSheaf R Y))
    (hX : ∀ i, NativeGlobalSectionsAcyclic R X (KX.obj.X i))
    (hY : ∀ i, NativeGlobalSectionsAcyclic R Y (KY.obj.X i))
    (aX : constantPlus R X ⟶ KX) (aY : constantPlus R Y ⟶ KY)
    [QuasiIso aX.hom] [QuasiIso aY.hom]
    (b : KY ⟶ directImagePlus R f KX)
    (square : aY.hom ≫ b.hom =
      Classical.choose (exists_constantDirectImageComplex R f) ≫
        directImageComplexMap R f aX.hom) (n : ℤ) :
    ordinaryContinuousPullback R f n ≫ computation R X KX hX aX n =
      computation R Y KY hY aY n ≫
        homologyMap (((nativeGlobalSections R Y).mapHomologicalComplex (.up ℤ)).map b.hom) n ≫
          homologyMap (globalPushforwardComplexIso R f KX.obj).hom n := by
  let JX := NativeStrictReplacementComparison.chosenPlus R X KX
  let JY := NativeStrictReplacementComparison.chosenPlus R Y KY
  let rX := NativeStrictReplacementComparison.augmentation R X KX
  let rY := NativeStrictReplacementComparison.augmentation R Y KY
  letI (i : ℤ) : Injective (JX.obj.X i) := by
    change Injective ((nativePlusInjectiveComplex R X KX).X i)
    infer_instance
  letI (i : ℤ) : Injective (JY.obj.X i) := by
    change Injective ((nativePlusInjectiveComplex R Y KY).X i)
    infer_instance
  letI : JX.obj.IsKInjective := by
    change (nativePlusInjectiveComplex R X KX).IsKInjective
    infer_instance
  letI : JY.obj.IsKInjective := by
    change (nativePlusInjectiveComplex R Y KY).IsKInjective
    infer_instance
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} R) f
  letI : P.PreservesInjectiveObjects := DirectImageInjectives.preserves R f
  letI (i : ℤ) : Injective ((directImagePlus R f JX).obj.X i) := by
    change Injective (P.obj (JX.obj.X i))
    infer_instance
  let v : KY ⟶ directImagePlus R f JX :=
    b ≫ ObjectProperty.homMk (directImageComplexMap R f rX.hom)
  obtain ⟨g, hg⟩ := StrictInjectiveLift.exists_lift rY v
  let uX : constantPlus R X ⟶ JX := aX ≫ rX
  let uY : constantPlus R Y ⟶ JY := aY ≫ rY
  letI : QuasiIso rX.hom := NativeStrictReplacementComparison.augmentation_quasiIso R X KX
  letI : QuasiIso rY.hom := NativeStrictReplacementComparison.augmentation_quasiIso R Y KY
  letI : QuasiIso uX.hom := by
    change QuasiIso (aX.hom ≫ rX.hom)
    infer_instance
  letI : QuasiIso uY.hom := by
    change QuasiIso (aY.hom ≫ rY.hom)
    infer_instance
  have hs : (constantToDerivedDirectImage R f).hom ≫
      (DirectImageAlternativeReplacement.targetArrow R f (constantPlus R X) JX uX).hom =
      uY.hom ≫ g.hom := by
    rw [DirectImageConstantReplacement.square]
    change _ = (aY.hom ≫ rY.hom) ≫ g.hom
    rw [Category.assoc, show rY.hom ≫ g.hom = v.hom from congrArg (fun z => z.hom) hg]
    let c : (constantPlus R Y).obj ⟶ directImageComplex R f (constantPlus R X).obj :=
      Classical.choose (exists_constantDirectImageComplex R f)
    change c ≫ directImageComplexMap R f (aX.hom ≫ rX.hom) =
      aY.hom ≫ (b.hom ≫ directImageComplexMap R f rX.hom)
    calc
      _ = (c ≫ directImageComplexMap R f aX.hom) ≫ directImageComplexMap R f rX.hom := by
        rw [DirectImageComposition.map_comp, Category.assoc]
      _ = (aY.hom ≫ b.hom) ≫ directImageComplexMap R f rX.hom :=
        congrArg (fun t => t ≫ directImageComplexMap R f rX.hom) square.symm
      _ = _ := Category.assoc _ _ _
  have hf := DirectImageAlternativeReplacement.formula R f
    (constantPlus R Y) (constantPlus R X) JY JX uY uX
    (constantToDerivedDirectImage R f) g.hom hs n
  let GX := (nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)
  let GY := (nativeGlobalSections R Y).mapHomologicalComplex (.up ℤ)
  have hXr := computation_anyReplacement R X KX hX aX JX.obj rX.hom n
  have hYr := computation_anyReplacement R Y KY hY aY JY.obj rY.hom n
  change (nativeHypercohomologyAnyReplacementIso R X (constantPlus R X) JX.obj uX.hom n).hom =
    computation R X KX hX aX n ≫ homologyMap (GX.map rX.hom) n at hXr
  change (nativeHypercohomologyAnyReplacementIso R Y (constantPlus R Y) JY.obj uY.hom n).hom =
    computation R Y KY hY aY n ≫ homologyMap (GY.map rY.hom) n at hYr
  change ordinaryContinuousPullback R f n ≫
      (nativeHypercohomologyAnyReplacementIso R X (constantPlus R X) JX.obj uX.hom n).hom =
    (nativeHypercohomologyAnyReplacementIso R Y (constantPlus R Y) JY.obj uY.hom n).hom ≫
      homologyMap (GY.map g.hom) n ≫
        homologyMap (globalPushforwardComplexIso R f JX.obj).hom n at hf
  rw [hXr, hYr] at hf
  have hg' : rY.hom ≫ g.hom = b.hom ≫ directImageComplexMap R f rX.hom :=
    congrArg (fun z => z.hom) hg
  have hm := congrArg (fun z => homologyMap (GY.map z) n) hg'
  simp only [Functor.map_comp, homologyMap_comp] at hm
  have hn := congrArg (fun z => homologyMap z n)
    (DirectImageComposition.globalIso_naturality R f rX.hom)
  simp only [homologyMap_comp] at hn
  letI : QuasiIso (GX.map rX.hom) :=
    nativeGlobalSectionsReplacementArrow_quasiIso R X KX hX
  apply (cancel_mono (homologyMap (GX.map rX.hom) n)).mp
  calc
    _ = computation R Y KY hY aY n ≫
        (homologyMap (GY.map rY.hom) n ≫ homologyMap (GY.map g.hom) n) ≫
          homologyMap (globalPushforwardComplexIso R f JX.obj).hom n := by
      simpa only [Category.assoc] using hf
    _ = computation R Y KY hY aY n ≫
        (homologyMap (GY.map b.hom) n ≫
          homologyMap (GY.map (directImageComplexMap R f rX.hom)) n) ≫
            homologyMap (globalPushforwardComplexIso R f JX.obj).hom n := by rw [hm]
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun z => computation R Y KY hY aY n ≫ (homologyMap (GY.map b.hom) n ≫ z)) hn

end CodexAIGC.RingAcyclicDirectImageComputation

#print axioms CodexAIGC.RingAcyclicDirectImageComputation.computation
#print axioms CodexAIGC.RingAcyclicDirectImageComputation.computation_anyReplacement
#print axioms CodexAIGC.RingAcyclicDirectImageComputation.ordinary_pullback
