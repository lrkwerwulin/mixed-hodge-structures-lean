import CodexAIGCRingContinuousCochainMaps
import CodexAIGCRingContinuousSheafPullback

/-! The genuine sheaf cochain pullback commutes with the genuine global
sheafification unit. On metrizable spaces its map is also the actual
locally-zero cokernel map under the selected quotient isomorphisms.
No identification with ordinaryContinuousPullback is asserted here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open ContinuousSingular
variable (R : Type) [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)

def continuousTopRawPullback :
    coefficientContinuousCochainComplex R (M := (⊤ : Opens Y)) ⟶
      coefficientContinuousCochainComplex R (M := (⊤ : Opens X)) :=
  (continuousCochainFunctor R).map (continuousOpenDomainMap f ⊤).op

theorem continuousRawPullback_top :
    continuousRawPullback R f ≫ (continuousSingularTopOpenCochainIso R (M := X)).hom =
      (continuousSingularTopOpenCochainIso R (M := Y)).hom ≫ continuousTopRawPullback R f := by
  change openContinuousCochainPullback R f.hom f.hom.continuous ≫
      openContinuousCochainPullback R (Subtype.val : (⊤ : Opens X) → X) continuous_subtype_val =
    openContinuousCochainPullback R (Subtype.val : (⊤ : Opens Y) → Y) continuous_subtype_val ≫
      openContinuousCochainPullback R (continuousOpenDomainMap f ⊤).hom
        (continuousOpenDomainMap f ⊤).hom.continuous
  rw [← openContinuousCochainPullback_comp R, ← openContinuousCochainPullback_comp R]
  rfl

def continuousWholeSheafPullback :
    continuousSingularSheafGlobalSectionsComplex R (M := Y) ⟶
      continuousSingularSheafGlobalSectionsComplex R (M := X) where
  f n := ((continuousPullbackSheafMap R f).f n).hom.app (op ⊤)
  comm' i j _ := congrArg (fun u => u.hom.app (op ⊤))
    ((continuousPullbackSheafMap R f).comm i j)

theorem continuousTopSheafificationUnit_pullback :
    continuousTopRawPullback R f ≫ continuousSingularTopSheafificationUnit R (M := X) =
      continuousSingularTopSheafificationUnit R (M := Y) ≫ continuousWholeSheafPullback R f := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (continuousPullbackSheafMap_unit R f n ⊤).symm

theorem continuousGlobalSheafificationUnit_pullback :
    continuousRawPullback R f ≫ continuousSingularGlobalSheafificationUnit R (M := X) =
      continuousSingularGlobalSheafificationUnit R (M := Y) ≫ continuousWholeSheafPullback R f := by
  dsimp only [continuousSingularGlobalSheafificationUnit]
  rw [← Category.assoc, continuousRawPullback_top, Category.assoc,
    continuousTopSheafificationUnit_pullback, Category.assoc]

/-- Native sections with the actual whole-section evaluation normalization. -/
def wholeNormalizedNativePullback :
    nativeContinuousSingularSheafGlobalSectionsComplex R (M := Y) ⟶
      nativeContinuousSingularSheafGlobalSectionsComplex R (M := X) :=
  (nativeContinuousSingularSheafGlobalSectionsIso R (M := Y)).hom ≫
    continuousWholeSheafPullback R f ≫
      (nativeContinuousSingularSheafGlobalSectionsIso R (M := X)).inv

theorem wholeNormalizedNativePullback_whole :
    wholeNormalizedNativePullback R f ≫
        (nativeContinuousSingularSheafGlobalSectionsIso R (M := X)).hom =
      (nativeContinuousSingularSheafGlobalSectionsIso R (M := Y)).hom ≫
        continuousWholeSheafPullback R f := by
  simp [wholeNormalizedNativePullback, Category.assoc]

theorem nativeGlobalSheafificationUnit_pullback :
    continuousRawPullback R f ≫ nativeContinuousSingularGlobalSheafificationUnit R (M := X) =
      nativeContinuousSingularGlobalSheafificationUnit R (M := Y) ≫ wholeNormalizedNativePullback R f := by
  apply (cancel_mono (nativeContinuousSingularSheafGlobalSectionsIso R (M := X)).hom).mp
  simp only [Category.assoc, nativeContinuousSingularGlobalSheafificationUnit_whole,
    wholeNormalizedNativePullback_whole]
  rw [← Category.assoc, nativeContinuousSingularGlobalSheafificationUnit_whole,
    continuousGlobalSheafificationUnit_pullback]

section NativeFormula
open NativeModuleSheaves NativeSheafCoefficients

local instance (T : TopCat.{0}) : (nativeGlobalSections R T).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology T) (ModuleCat.{0} R)).Additive :=
    Functor.additive_of_preserves_binary_products _
  infer_instance

local instance : (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).Additive :=
  Functor.additive_of_preserves_binary_products _

private def nativePointPushforwardIso (A : ModuleSheaf R X) :
    (nativeGlobalSections R Y).obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj A) ≅
      (nativeGlobalSections R X).obj A :=
  (globalSectionsWholeIso Y R).app ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj A) ≪≫
    ((globalSectionsWholeIso X R).app A).symm

/-- The genuine native sections/pushforward comparison, normalized by the
whole-section identity on the preimage of the top open. -/
def continuousNativePushforwardSectionsIso
    (C : CochainComplex (ModuleSheaf R X) ℕ) :
    ((nativeGlobalSections R Y).mapHomologicalComplex (.up ℕ)).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).mapHomologicalComplex (.up ℕ)).obj C) ≅
      ((nativeGlobalSections R X).mapHomologicalComplex (.up ℕ)).obj C :=
  Hom.isoOfComponents (fun n => nativePointPushforwardIso R f (C.X n)) (by
    intro i j _
    symm
    have hY := (globalSectionsWholeIso Y R).hom.naturality
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map (C.d i j))
    have hX : (wholeSections Y R).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map (C.d i j)) ≫
        (globalSectionsWholeIso X R).inv.app (C.X j) =
      (globalSectionsWholeIso X R).inv.app (C.X i) ≫
        (nativeGlobalSections R X).map (C.d i j) :=
      (globalSectionsWholeIso X R).inv.naturality (C.d i j)
    change
      (wholeSections Y R).map ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map (C.d i j)) ≫
        (globalSectionsWholeIso X R).inv.app (C.X j) =
      (globalSectionsWholeIso X R).inv.app (C.X i) ≫ (nativeGlobalSections R X).map (C.d i j)
      at hX
    change (nativeGlobalSections R Y).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map (C.d i j)) ≫
        ((globalSectionsWholeIso Y R).hom.app _ ≫ (globalSectionsWholeIso X R).inv.app _) =
      ((globalSectionsWholeIso Y R).hom.app _ ≫ (globalSectionsWholeIso X R).inv.app _) ≫
        (nativeGlobalSections R X).map (C.d i j)
    rw [← Category.assoc, hY, Category.assoc]
    simpa only [Category.assoc] using congrArg
      (fun q => (globalSectionsWholeIso Y R).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj (C.X i)) ≫ q) hX)

def actualNativeSheafPullback :
    nativeContinuousSingularSheafGlobalSectionsComplex R (M := Y) ⟶
      nativeContinuousSingularSheafGlobalSectionsComplex R (M := X) :=
  ((nativeGlobalSections R Y).mapHomologicalComplex (.up ℕ)).map (continuousPullbackSheafMap R f) ≫
    (continuousNativePushforwardSectionsIso R f (continuousCochainSheafComplex R X)).hom

theorem actualNativeSheafPullback_normalization :
    actualNativeSheafPullback R f = wholeNormalizedNativePullback R f := by
  apply HomologicalComplex.hom_ext
  intro n
  have h : (nativeGlobalSections R Y).map ((continuousPullbackSheafMap R f).f n) ≫
      (globalSectionsWholeIso Y R).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj ((continuousCochainSheafComplex R X).X n)) =
    (globalSectionsWholeIso Y R).hom.app ((continuousCochainSheafComplex R Y).X n) ≫
      ((continuousPullbackSheafMap R f).f n).hom.app (op ⊤) :=
    (globalSectionsWholeIso Y R).hom.naturality ((continuousPullbackSheafMap R f).f n)
  change (nativeGlobalSections R Y).map ((continuousPullbackSheafMap R f).f n) ≫
      (globalSectionsWholeIso Y R).hom.app _ =
    (globalSectionsWholeIso Y R).hom.app _ ≫
      ((continuousPullbackSheafMap R f).f n).hom.app (op (⊤ : Opens Y)) at h
  change (nativeGlobalSections R Y).map ((continuousPullbackSheafMap R f).f n) ≫
      ((globalSectionsWholeIso Y R).hom.app _ ≫ (globalSectionsWholeIso X R).inv.app _) =
    ((globalSectionsWholeIso Y R).hom.app _ ≫
      ((continuousPullbackSheafMap R f).f n).hom.app (op ⊤)) ≫
        (globalSectionsWholeIso X R).inv.app _
  simpa only [Category.assoc] using congrArg
    (fun q => q ≫ (globalSectionsWholeIso X R).inv.app
      ((continuousCochainSheafComplex R X).X n)) h

theorem actualNativeGlobalSheafificationUnit_pullback :
    continuousRawPullback R f ≫ nativeContinuousSingularGlobalSheafificationUnit R (M := X) =
      nativeContinuousSingularGlobalSheafificationUnit R (M := Y) ≫ actualNativeSheafPullback R f := by
  rw [actualNativeSheafPullback_normalization]
  exact nativeGlobalSheafificationUnit_pullback R f

end NativeFormula

variable [MetrizableSpace X] [MetrizableSpace Y]

theorem locallyZeroCochainQuotientPullback_whole :
    locallyZeroCochainQuotientPullback R f ≫ (locallyZeroCochainQuotientIso R (M := X)).hom =
      (locallyZeroCochainQuotientIso R (M := Y)).hom ≫ continuousWholeSheafPullback R f := by
  apply (cancel_epi (cokernel.π (locallyZeroContinuousCochainInclusion R (M := Y)))).mp
  rw [← Category.assoc, locallyZeroCochainQuotientPullback_projection, Category.assoc,
    locallyZeroCochainQuotient_projection, ← Category.assoc,
    locallyZeroCochainQuotient_projection, continuousGlobalSheafificationUnit_pullback]

theorem locallyZeroCochainQuotientPullback_native :
    locallyZeroCochainQuotientPullback R f ≫
        (locallyZeroCochainQuotientNativeIso R (M := X)).hom =
      (locallyZeroCochainQuotientNativeIso R (M := Y)).hom ≫ wholeNormalizedNativePullback R f := by
  apply (cancel_epi (cokernel.π (locallyZeroContinuousCochainInclusion R (M := Y)))).mp
  rw [← Category.assoc, locallyZeroCochainQuotientPullback_projection, Category.assoc,
    locallyZeroCochainQuotient_native_projection, ← Category.assoc,
    locallyZeroCochainQuotient_native_projection, nativeGlobalSheafificationUnit_pullback]

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousRawPullback_top
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousGlobalSheafificationUnit_pullback
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.nativeGlobalSheafificationUnit_pullback
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.locallyZeroCochainQuotientPullback_whole
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.locallyZeroCochainQuotientPullback_native
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.actualNativeSheafPullback_normalization
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.actualNativeGlobalSheafificationUnit_pullback
