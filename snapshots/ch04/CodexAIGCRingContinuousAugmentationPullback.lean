import CodexAIGCRingContinuousSheafPullback
import CodexAIGCPetersSteenbrinkCh04TopologicalCohomologyCore

/-! The actual continuous cochain augmentation agrees with the chapter's
actual normalized constantDirectImageUnit. No local-contractibility or
quasi-isomorphism conclusion is assumed in this naturality square. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open ContinuousSingular NativeSheafCoefficients PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)

private abbrev pushP := TopCat.Presheaf.pushforward (ModuleCat.{0} R) f
private abbrev unitP (T : TopCat.{0}) :=
  toSheafify (Opens.grothendieckTopology T) ((continuousCochainPresheafComplex R T).X 0)

theorem continuousConstantZeroCochain_pullback :
    ModuleCat.ofHom (X := ModuleCat.of R R)
        (Y := ((continuousCochainFunctor R).obj (op Y)).X 0)
        (continuousConstantZeroCochain R Y) ≫
        ((continuousCochainFunctor R).map f.op).f 0 =
      ModuleCat.ofHom (X := ModuleCat.of R R)
        (Y := ((continuousCochainFunctor R).obj (op X)).X 0)
        (continuousConstantZeroCochain R X) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change R at r
  apply LinearMap.ext
  intro x
  have h := ConcreteCategory.congr_hom (continuousChainAugmentation_naturality R f) x
  change r • (continuousChainAugmentation R Y)
      ((((continuousChainFunctor R).map f).f 0) x) =
    r • (continuousChainAugmentation R X) x
  exact congrArg (fun z => r • z) h

theorem continuousPresheafConstant_pullback :
    continuousConstantPresheafAugmentation R (M := Y) ≫ continuousPullbackPresheafDegree R f 0 =
      (pushP R f).map (continuousConstantPresheafAugmentation R (M := X)) := by
  apply NatTrans.ext
  funext U
  exact continuousConstantZeroCochain_pullback R (continuousOpenDomainMap f U.unop)

theorem constantDirectImageUnit_presheaf :
    constantSectionUnit R Y ≫ (constantDirectImageUnit R f).hom =
      (pushP R f).map (constantSectionUnit R X) := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ((constantDirectImageUnit R f).hom.app U).hom
      (((constantSectionUnit R Y).app U).hom r) =
    ((constantSectionUnit R X).app (op ((Opens.map f).obj U.unop))).hom r
  exact (Classical.choose_spec (exists_constantDirectImageUnit R f)).1 U.unop r

private theorem continuous_constant_eta (T : TopCat.{0}) :
    constantSectionUnit R T ≫ (continuousConstantSheafAugmentationZero R T).hom =
      continuousConstantPresheafAugmentation R (M := T) ≫ unitP R T :=
  ((sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat.{0} R)).unit.naturality
    (continuousConstantPresheafAugmentation R (M := T))).symm

/-- This is the square for the existing chapter constant-sheaf arrow,
not a newly chosen map on cohomology objects. -/
theorem continuousConstantAugmentation_pullback :
    continuousConstantSheafAugmentationZero R Y ≫ continuousPullbackSheafDegree R f 0 =
      constantDirectImageUnit R f ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map
        (continuousConstantSheafAugmentationZero R X) := by
  let A := (Functor.const (Opens Y)ᵒᵖ).obj (ModuleCat.of R R)
  let B := (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj
    ((continuousCochainSheafComplex R X).X 0)
  apply ((sheafificationAdjunction (Opens.grothendieckTopology Y) (ModuleCat.{0} R)).homEquiv A B).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change constantSectionUnit R Y ≫
      ((continuousConstantSheafAugmentationZero R Y).hom ≫ (continuousPullbackSheafDegree R f 0).hom) =
    constantSectionUnit R Y ≫
      ((constantDirectImageUnit R f).hom ≫ (pushP R f).map
        (continuousConstantSheafAugmentationZero R X).hom)
  have hunit := continuousPullbackSheafDegree_unit R f 0
  change unitP R Y ≫ (continuousPullbackSheafDegree R f 0).hom =
    continuousPullbackPresheafDegree R f 0 ≫ (pushP R f).map (unitP R X) at hunit
  calc
    _ = continuousConstantPresheafAugmentation R (M := Y) ≫ unitP R Y ≫
        (continuousPullbackSheafDegree R f 0).hom := by
      rw [← Category.assoc, continuous_constant_eta, Category.assoc]
    _ = continuousConstantPresheafAugmentation R (M := Y) ≫
        (continuousPullbackPresheafDegree R f 0 ≫ (pushP R f).map (unitP R X)) :=
      congrArg (fun q => continuousConstantPresheafAugmentation R (M := Y) ≫ q) hunit
    _ = (pushP R f).map
        (continuousConstantPresheafAugmentation R (M := X) ≫ unitP R X) := by
      rw [← Category.assoc, continuousPresheafConstant_pullback, ← Functor.map_comp]
    _ = (pushP R f).map
        (constantSectionUnit R X ≫ (continuousConstantSheafAugmentationZero R X).hom) :=
      congrArg (pushP R f).map (continuous_constant_eta R X).symm
    _ = _ := by
      rw [Functor.map_comp, ← constantDirectImageUnit_presheaf, Category.assoc]

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousConstantZeroCochain_pullback
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousPresheafConstant_pullback
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.constantDirectImageUnit_presheaf
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousConstantAugmentation_pullback
