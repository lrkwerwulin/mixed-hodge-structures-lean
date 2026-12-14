import CodexAIGCLogWeightPresheafInclusion
import CodexAIGCSec02ResidueCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.LogWeightInclusionNormalization

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  LogWeightPresheafComplex LogWeightQuotientTransport

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev F : LogWeightPresheafComplex.P (X := X) ⥤ ModuleSheaf ℂ X.space :=
  SheafifiedLocalExactness.sheafify ℂ X.space

private abbrev E := ComplexShape.embeddingUpNat

/-- The original raw subtype map, before sheafification. -/
def rawSubtype (p : ℕ) (m : ℤ) : logWeightPresheaf D p m ⟶ logFormPresheaf D p where
  app V := ModuleCat.ofHom (logWeightSubmodule D V.unop p m).subtype
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    rfl

theorem sheafInclusion_eq (p : ℕ) (m : ℤ) :
    logWeightSheafInclusion D p m = (F (X := X)).map (rawSubtype D p m) := rfl

/-- Normalize the actual selected integer-complex inclusion at a natural
degree by its original defining predicate. Re-proving that same existential
predicate changes no choice: its proofs are propositionally irrelevant. -/
theorem component_nat (m : ℤ) (h : ClosedUnderDerivative D m) (p : ℕ) :
    (LogWeightPresheafInclusion.inclusion D m h).f (p : ℤ) =
      (F (X := X)).map ((natComplex D m h).extendXIso E (rfl : E.f p = (p : ℤ))).hom ≫
        logWeightSheafInclusion D p m ≫
          ((logarithmicDeRhamNat D).extendXIso E (rfl : E.f p = (p : ℤ))).inv := by
  have hex : ∃ f : ((sectionsToSheaf X).obj (intComplex D m h)).X (p : ℤ) ⟶
      (logarithmicDeRham D).X (p : ℤ),
      ∀ (q : ℕ) (hq : E.f q = (p : ℤ)), f =
        (F (X := X)).map ((natComplex D m h).extendXIso E hq).hom ≫
          logWeightSheafInclusion D q m ≫
            ((logarithmicDeRhamNat D).extendXIso E hq).inv := by
    refine ⟨(F (X := X)).map ((natComplex D m h).extendXIso E (rfl : E.f p = (p : ℤ))).hom ≫
      logWeightSheafInclusion D p m ≫
        ((logarithmicDeRhamNat D).extendXIso E (rfl : E.f p = (p : ℤ))).inv, ?_⟩
    intro q hq
    have hqp : q = p := Int.ofNat.inj hq
    subst q
    rfl
  have hactual : (LogWeightPresheafInclusion.inclusion D m h).f (p : ℤ) =
      Classical.choose hex := rfl
  rw [hactual]
  exact Classical.choose_spec hex p rfl

/-- The actual sheafified subtype acts on original sections by the actual
logarithmic section unit, with no unnormalized object isomorphism. -/
theorem unit_subtype (p : ℕ) (m : ℤ) :
    toSheafify (Opens.grothendieckTopology X.space) (logWeightPresheaf D p m) ≫
        (logWeightSheafInclusion D p m).hom =
      rawSubtype D p m ≫ logSectionUnit D p := by
  change toSheafify (Opens.grothendieckTopology X.space) (logWeightPresheaf D p m) ≫
      sheafifyMap (Opens.grothendieckTopology X.space) (rawSubtype D p m) =
    rawSubtype D p m ≫ toSheafify (Opens.grothendieckTopology X.space) (logFormPresheaf D p)
  exact (toSheafify_naturality (Opens.grothendieckTopology X.space) (rawSubtype D p m)).symm

end CodexAIGC.LogWeightInclusionNormalization

#print axioms CodexAIGC.LogWeightInclusionNormalization.sheafInclusion_eq
#print axioms CodexAIGC.LogWeightInclusionNormalization.component_nat
#print axioms CodexAIGC.LogWeightInclusionNormalization.unit_subtype
