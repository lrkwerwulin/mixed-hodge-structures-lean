import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCDirectImageLocalAcyclicity
import CodexAIGCDirectImageAlternativeReplacement
import CodexAIGCRingFlasqueGodementAcyclic
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! The original Godement complex in Lemma 4.9 computes the higher
direct image of the original constant sheaf along the complement inclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.GodementConstantDirectImageStalkModel

open MixedHodge.NativeModuleSheaves MixedHodge.NativeGodement
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.RingFlasque

variable (R : Type) [CommRing R]

private theorem pullbackOpen_isFlasque {S : TopCat} (V : Opens S)
    (A : ModuleSheaf R S) [TopCat.Sheaf.IsFlasque A] :
    TopCat.Sheaf.IsFlasque
      ((TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj A) := by
  let h := V.isOpenEmbedding
  let B := (h.sheafPullback (ModuleCat R)).obj A
  let forgetSheaf := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of V)) (ModuleCat R)
  let F := forgetSheaf.obj ((TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj A)
  let G := forgetSheaf.obj B
  let e : F ≅ G := forgetSheaf.mapIso
    ((h.sheafPullbackIso (ModuleCat R)).app A)
  constructor
  intro U W u
  change Epi (F.map u)
  haveI : Epi (G.map u) := by
    change Epi (A.obj.map (h.functor.op.map u))
    infer_instance
  haveI : Epi (e.inv.app U ≫ F.map u) := by
    rw [← e.inv.naturality u]
    infer_instance
  exact epi_of_epi (e.inv.app U) _

private theorem restrictedGodementTerm_acyclic {S : TopCat} (V : Opens S)
    (A : ModuleSheaf R S) (i : ℤ) :
    NativeGlobalSectionsAcyclic R (TopCat.of V)
      ((TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj
        ((nativeGodementObjectBoundedComplex R S A).obj.X i)) := by
  let P := TopCat.Sheaf.pullback (ModuleCat R) V.inclusion'
  let K := (resolutionFunctor R S).obj A
  by_cases hi : 0 ≤ i
  · have he : ComplexShape.embeddingUpNat.f (Int.toNat i) = i := by
      exact Int.toNat_of_nonneg hi
    let E := ((quotientIterFunctor R S (Int.toNat i)).obj A)
    haveI : TopCat.Sheaf.IsFlasque ((degreeZeroFunctor R S).obj E) :=
      ringGodement_isFlasque R E
    haveI : TopCat.Sheaf.IsFlasque (P.obj ((degreeZeroFunctor R S).obj E)) :=
      pullbackOpen_isFlasque R V _
    let e : P.obj ((nativeGodementObjectBoundedComplex R S A).obj.X i) ≅
        P.obj ((degreeZeroFunctor R S).obj E) :=
      P.mapIso (K.extendXIso ComplexShape.embeddingUpNat he)
    exact nativeGlobalSectionsAcyclic_of_iso R (TopCat.of V) e.symm
      (ringFlasqueSheaf_globalSectionsAcyclic R _)
  · letI : P.IsLeftAdjoint :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) V.inclusion').isLeftAdjoint
    apply nativeGlobalSectionsAcyclic_of_isZero
    exact P.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat i (by
      intro j hj
      change (j : ℤ) = i at hj
      omega))

theorem godementDirectImageResolution_quasiIso {S T : TopCat} (f : S ⟶ T)
    (A : ModuleSheaf R S) :
    QuasiIso (directImageToDerived R f (nativeGodementObjectBoundedComplex R S A)) := by
  apply DirectImageLocalAcyclicity.quasiIso
  intro x V hx
  exact ⟨V, hx, le_rfl, restrictedGodementTerm_acyclic R _ A⟩

/-- Compare the existing complex of Lemma 4.9 to the prescribed derived
direct image by comparing both to the same strict injective replacement. -/
def homologyIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    (godementDirectImageConstant R D).homology k ≅
      ((derivedDirectImagePlus R D.inclusion (constantPlus R (TopCat.of D.openComplement))).obj).homology k := by
  let S := TopCat.of D.openComplement
  let A := constantSheaf R S
  let C := constantPlus R S
  let K := nativeGodementObjectBoundedComplex R S A
  let J := NativeStrictReplacementComparison.chosenPlus R S K
  let r := NativeStrictReplacementComparison.augmentation R S K
  let e : (nativeSheafObjectAsBoundedComplex R S A).obj ≅ C.obj :=
    extendSingleIso ComplexShape.embeddingUpNat A 0 0 rfl
  let a : C ⟶ K :=
    ObjectProperty.homMk (e.inv ≫ (nativeGodementObjectBoundedAugmentation R S A).hom)
  letI : QuasiIso (nativeGodementObjectBoundedAugmentation R S A).hom :=
    nativeGodementObjectBoundedAugmentation_quasiIso R S A
  letI : QuasiIso e.inv := by infer_instance
  letI : QuasiIso a.hom := by
    change QuasiIso (e.inv ≫ (nativeGodementObjectBoundedAugmentation R S A).hom)
    infer_instance
  let u : C ⟶ J := a ≫ r
  letI : QuasiIso r.hom := NativeStrictReplacementComparison.augmentation_quasiIso R S K
  letI : QuasiIso u.hom := by
    change QuasiIso (a.hom ≫ r.hom)
    infer_instance
  letI : K.obj.IsStrictlyGE (nativePlusLowerBound R S K) :=
    nativePlusLowerBound_isStrictlyGE R S K
  letI (i : ℤ) : Injective (J.obj.X i) := by
    change Injective ((nativePlusInjectiveComplex R S K).X i)
    exact nativeComplexInjectiveReplacement_degree_injective R S K.obj (nativePlusLowerBound R S K) i
  letI : J.obj.IsKInjective := NativeStrictReplacementNormalization.chosen_kInjective R S K
  letI : QuasiIso (directImageComplexMap R D.inclusion r.hom) :=
    godementDirectImageResolution_quasiIso R D.inclusion A
  let b := (DirectImageAlternativeReplacement.targetArrow R D.inclusion C J u).hom
  letI : QuasiIso b := DirectImageAlternativeReplacement.targetArrow_quasiIso R D.inclusion C J u
  exact asIso (homologyMap (directImageComplexMap R D.inclusion r.hom) k) ≪≫
    (asIso (homologyMap b k)).symm

end CodexAIGC.GodementConstantDirectImageStalkModel

#print axioms CodexAIGC.GodementConstantDirectImageStalkModel.godementDirectImageResolution_quasiIso
#print axioms CodexAIGC.GodementConstantDirectImageStalkModel.homologyIso
