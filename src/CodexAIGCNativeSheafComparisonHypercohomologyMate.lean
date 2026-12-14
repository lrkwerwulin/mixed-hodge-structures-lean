import CodexAIGCNativeFlatHypercohomologyRestriction
import CodexAIGCComparisonChains

/-! Genuine raw source-linear sheaf comparisons give the canonical scalar
hypercohomology mate. The mate is not assumed invertible. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def hypercohomologyComparisonFunctor (T : Type) [Ring T] (n : ℤ) :
    CochainComplex.Plus (ModuleSheaf T X) ⥤ ModuleCat T :=
  (CochainComplex.Plus.quasiIso (ModuleSheaf T X)).Q ⋙ nativeHypercohomologyFunctor T X n

lemma hypercohomologyComparisonFunctor_inverts (T : Type) [Ring T] (n : ℤ) :
    (CochainComplex.Plus.quasiIso (ModuleSheaf T X)).IsInvertedBy
      (hypercohomologyComparisonFunctor X T n) := by
  intro A B g hg
  letI : IsIso ((CochainComplex.Plus.quasiIso (ModuleSheaf T X)).Q.map g) :=
    Localization.inverts (CochainComplex.Plus.quasiIso (ModuleSheaf T X)).Q
      (CochainComplex.Plus.quasiIso (ModuleSheaf T X)) g hg
  change IsIso ((nativeHypercohomologyFunctor T X n).map _)
  infer_instance

abbrev SourceLinearSheafComparison
    (C : CochainComplex.Plus (ModuleSheaf R X)) (D : CochainComplex.Plus (ModuleSheaf S X)) :=
  Comparison.PseudoMorphism (CochainComplex.Plus.quasiIso (ModuleSheaf R X))
    C (restrictPlus X f D)

def sourceLinearSheafHypercohomologyMate (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R X)} {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X f C D) (n : ℤ) :
    (ModuleCat.extendScalars f).obj ((hypercohomologyComparisonFunctor X R n).obj C) ⟶
      (hypercohomologyComparisonFunctor X S n).obj D :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
    (p.realize (hypercohomologyComparisonFunctor X R n)
      (hypercohomologyComparisonFunctor_inverts X R n) ≫
        (flatRestrictHypercohomologyIso X f hf D n).hom)

end CodexAIGC.MixedHodge.NativeSheafCoefficients