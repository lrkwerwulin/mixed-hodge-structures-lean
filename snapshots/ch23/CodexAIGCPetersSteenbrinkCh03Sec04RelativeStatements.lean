import CodexAIGCPetersSteenbrinkCh03Sec04SheafStatements
import CodexAIGCNativeHypercohomologySourceCone
import CodexAIGCFieldMixedTransport

/-! The MHS and exact sequence of Example 3.24 live on the actual
hypercohomology of Cone(f)[-1]. All maps use the fixed cone sequence. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04.Sheaves
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves NativeSheafCoefficients

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {X : TopCat} {H J : NativeGeneralSheafMixedHodgeComplex R X}
  (f : NativeGeneralSheafMixedHodgeComplex.Hom H J)

def relativePlus : CochainComplex.Plus (ModuleSheaf R X) :=
  Ch04.shiftPlus R X (nativeBoundedMappingCone R X f.source) (-1)

abbrev relativeHypercohomology (n : ℤ) :=
  (hypercohomologyComparisonFunctor X R n).obj (relativePlus f)

private def conePlusIso (P : ConeMixedHodgePresentation f) :
    P.mixed.source ≅ nativeBoundedMappingCone R X f.source where
  hom := ObjectProperty.homMk P.sourceIso.hom
  inv := ObjectProperty.homMk P.sourceIso.inv
  hom_inv_id := by apply ObjectProperty.hom_ext; exact P.sourceIso.hom_inv_id
  inv_hom_id := by apply ObjectProperty.hom_ext; exact P.sourceIso.inv_hom_id

def relativeHypercohomologyIso (P : ConeMixedHodgePresentation f) (n : ℤ) :
    relativeHypercohomology f n ≅ sheafHypercohomology P.mixed (n-1) :=
  Ch04.hypercohomologyShiftIso R X (nativeBoundedMappingCone R X f.source) (-1) n ≪≫
    (hypercohomologyComparisonFunctor X R (n-1)).mapIso (conePlusIso f P).symm

theorem relativeHypercohomology_finite (P : ConeMixedHodgePresentation f) (n : ℤ) :
    Module.Finite R (relativeHypercohomology f n) := by
  letI := P.mixed.cohomology_finite (n-1)
  exact Module.Finite.equiv (relativeHypercohomologyIso f P n).symm.toLinearEquiv

def relativeMixedHodge (P : ConeMixedHodgePresentation f) (E : ConeHypercohomologyLongExact f P) (n : ℤ) :
    letI := relativeHypercohomology_finite f P n
    CanonicalRationalization.MixedHodgeStructure R (relativeHypercohomology f n) := by
  letI := relativeHypercohomology_finite f P n
  exact {
    fieldHodge := (E.coneHodge (n-1)).fieldHodge.transport
      ((relativeHypercohomologyIso f P n).toLinearEquiv.baseChange R
        (CanonicalRationalization.Carrier R) _ _) }

def relativeToSource (P : ConeMixedHodgePresentation f) (E : ConeHypercohomologyLongExact f P) (n : ℤ) :
    relativeHypercohomology f n ⟶ sheafHypercohomology H n :=
  (relativeHypercohomologyIso f P n).hom ≫
    ModuleCat.ofHom (E.connecting (n-1)).linear ≫
      eqToHom (congrArg (fun i => sheafHypercohomology H i) (by omega : n-1+1=n))

def targetToRelative (P : ConeMixedHodgePresentation f) (E : ConeHypercohomologyLongExact f P) (n : ℤ) :
    sheafHypercohomology J n ⟶ relativeHypercohomology f (n+1) :=
  ModuleCat.ofHom (E.inclusion n).linear ≫
    eqToHom (congrArg (fun i => sheafHypercohomology P.mixed i) (by omega : n=n+1-1)) ≫
      (relativeHypercohomologyIso f P (n+1)).inv

/-- The actual shifted-cone sequence, with its inherited MHSs and
with all three exactness positions in each degree. -/
theorem example_3_24_actualRelativeSequence (P : ConeMixedHodgePresentation f)
    (E : ConeHypercohomologyLongExact f P) :
    letI : ∀ n : ℤ, Module.Finite R (relativeHypercohomology f n) := relativeHypercohomology_finite f P
    ∃ (u : ∀ n : ℤ, RationalizedCoefficientMixedHodgeMorphism
        (relativeMixedHodge f P E n) (E.sourceHodge n))
      (v : ∀ n : ℤ, RationalizedCoefficientMixedHodgeMorphism
        (E.targetHodge n) (relativeMixedHodge f P E (n+1))),
      (∀ n, (u n).linear = (relativeToSource f P E n).hom) ∧
      (∀ n, (v n).linear = (targetToRelative f P E n).hom) ∧
      (∀ n, Function.Exact (u n).linear (E.forward n).linear) ∧
      (∀ n, Function.Exact (E.forward n).linear (v n).linear) ∧
      (∀ n, Function.Exact (v n).linear (u (n+1)).linear) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04.Sheaves
