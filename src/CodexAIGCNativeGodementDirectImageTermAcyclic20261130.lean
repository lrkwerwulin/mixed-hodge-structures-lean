import CodexAIGCNativeGodementDirectImageDegreeExact20261130
import CodexAIGCNativeGodementFiniteTotalTerms20261130
import CodexAIGCNativeGodementFamilyInjectives
import CodexAIGCDerivedAcyclicImageCriterion
import CodexAIGCInjectiveResolutionAdditivity
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Actual direct-image acyclicity of Godement terms

The product-skyscraper family functor is exact and preserves injective
objects.  Its composite with the specified spatial pushforward is exact
because its epimorphisms are epic on every open set.  The existing derived
image criterion therefore proves the vanishing of all positive right
derived direct images of every actual Godement resolution term.

For a complex with a strict lower bound, each total term has only finitely
many nonzero diagonal summands.  The same vanishing follows from its
canonical finite-biproduct presentation and additivity of right derived
direct image.  No acyclicity hypothesis is imposed on the input sheaf.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
attribute [local instance] Abelian.hasFiniteBiproducts

namespace CodexAIGC.MixedHodge.NativeGodement.DirectImageTermAcyclicity

variable (R : Type) [CommRing R] {S T : TopCat.{0}} (f : S ⟶ T)

local instance push_isRightAdjoint :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).IsRightAdjoint :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f).isRightAdjoint

local instance push_additive : (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The actual family functor followed by the specified direct image. -/
def familyDirectImage : ModuleFamily R S ⥤ SheafCategory R T :=
  familySkyscraperFunctor R S ⋙ TopCat.Sheaf.pushforward (ModuleCat R) f

instance familyDirectImage_preservesEpimorphisms :
    (familyDirectImage R f).PreservesEpimorphisms where
  preserves {A B} u hu := by
    letI := hu
    apply (TopCat.Sheaf.forget (ModuleCat R) T).epi_of_epi_map
    apply (NatTrans.epi_iff_epi_app _).mpr
    intro U
    change Epi (((familySkyscraperFunctor R S).map u).hom.app
      (op (Opens.comap f.hom U.unop)))
    exact DirectImageDegreeExactness.familySkyscraper_map_app_epi R S u
      (op (Opens.comap f.hom U.unop))

instance familyDirectImage_preservesFiniteLimits :
    PreservesFiniteLimits (familyDirectImage R f) := by
  dsimp only [familyDirectImage]
  infer_instance

instance familyDirectImage_additive : (familyDirectImage R f).Additive :=
  Functor.additive_of_preserves_binary_products _

instance familyDirectImage_preservesHomology :
    (familyDirectImage R f).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Acyclicity is a conclusion about the actual right derived functor,
obtained by applying the exact functor to an injective resolution. -/
theorem higherDirectImage_familySkyscraper_zero (A : ModuleFamily R S) (n : ℕ) :
    IsZero (((TopCat.Sheaf.pushforward (ModuleCat R) f).rightDerived (n+1)).obj
      ((familySkyscraperFunctor R S).obj A)) := by
  letI : ((familySkyscraperFunctor R S) ⋙
      TopCat.Sheaf.pushforward (ModuleCat R) f).PreservesHomology :=
    familyDirectImage_preservesHomology R f
  exact AcyclicResolution.higherDerived_image_zero (familySkyscraperFunctor R S)
    (TopCat.Sheaf.pushforward (ModuleCat R) f) A n

theorem higherDirectImage_degreeZero_zero (A : SheafCategory R S) (n : ℕ) :
    IsZero (((TopCat.Sheaf.pushforward (ModuleCat R) f).rightDerived (n+1)).obj
      ((degreeZeroFunctor R S).obj A)) :=
  (higherDirectImage_familySkyscraper_zero R f ((allStalksFunctor R S).obj A) n).of_iso
    ((((TopCat.Sheaf.pushforward (ModuleCat R) f).rightDerived (n+1)).mapIso
      ((familyDegreeZeroIso R S).app A)).symm)

theorem higherDirectImage_resolutionTerm_zero
    (A : SheafCategory R S) (j n : ℕ) :
    IsZero (((TopCat.Sheaf.pushforward (ModuleCat R) f).rightDerived (n+1)).obj
      (((resolutionFunctor R S).obj A).X j)) :=
  higherDirectImage_degreeZero_zero R f ((quotientIterFunctor R S j).obj A) n

/-- Additivity of the actual object right derived direct image. -/
instance rightDerived_additive (n : ℕ) :
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).rightDerived n).Additive := by
  letI : (injectiveResolutions (SheafCategory R S)).Additive :=
    { map_add := by
        intro A B u v
        exact AcyclicResolution.injectiveResolutions_map_add _ u v }
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
  infer_instance

theorem higherDirectImage_integerResolutionTerm_zero
    (A : SheafCategory R S) (j : ℤ) (n : ℕ) :
    IsZero (((TopCat.Sheaf.pushforward (ModuleCat R) f).rightDerived (n+1)).obj
      (((integerResolutionFunctor R S).obj A).X j)) := by
  let D := (TopCat.Sheaf.pushforward (ModuleCat R) f).rightDerived (n+1)
  let E := (resolutionFunctor R S).obj A
  by_cases hj : 0 ≤ j
  · have he : ComplexShape.embeddingUpNat.f (Int.toNat j) = j := by
      change (j.toNat : ℤ) = j
      exact Int.toNat_of_nonneg hj
    exact (higherDirectImage_resolutionTerm_zero R f A (Int.toNat j) n).of_iso
      (D.mapIso (E.extendXIso ComplexShape.embeddingUpNat he))
  · exact D.map_isZero (E.isZero_extend_X ComplexShape.embeddingUpNat j (by
      intro k hk
      change (k : ℤ) = j at hk
      omega))

/-- Every term of the bounded total Godement resolution is genuinely
acyclic for the specified spatial direct image. -/
theorem higherDirectImage_totalTerm_zero
    (K : CochainComplex (SheafCategory R S) ℤ) (d : ℤ) [K.IsStrictlyGE d]
    (k : ℤ) (n : ℕ) :
    IsZero (((TopCat.Sheaf.pushforward (ModuleCat R) f).rightDerived (n+1)).obj
      (((totalResolutionFunctor R S).obj K).X k)) := by
  let D := (TopCat.Sheaf.pushforward (ModuleCat R) f).rightDerived (n+1)
  let A := FiniteTotalTerms.finiteTerm R S K d k
  have hA (i : FiniteTotalTerms.Support d k) : IsZero (D.obj (A i)) := by
    exact higherDirectImage_integerResolutionTerm_zero R f
      (K.X i.1.1.1) i.1.1.2 n
  have hz : IsZero (⨁ (D.obj ∘ A)) := by
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext'
    intro i
    exact (hA i).eq_of_src _ _
  exact hz.of_iso
    (D.mapIso (FiniteTotalTerms.iso R S K d k) ≪≫ D.mapBiproduct A)

end CodexAIGC.MixedHodge.NativeGodement.DirectImageTermAcyclicity
