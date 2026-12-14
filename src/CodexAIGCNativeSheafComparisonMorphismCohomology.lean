import CodexAIGCNativeGeneralSheafHodgeMorphisms
import CodexAIGCNativeGeneralSheafMixedHodgeMorphisms
import CodexAIGCNativeFlatHypercohomologyRestrictionNaturality

/-! Actual: actual κ diagrams give the canonical scalar-Hn
commuting square. No scalar mate isomorphism is assumed by this lemma.
In particular it applies to the first MHC comparison without strengthening
its defining rationalized sheaf-QI condition to hypercohomology base change. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory Comparison NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma sourceLinearSheafHypercohomologyMate_square (hf : f.Flat)
    {C C' : CochainComplex.Plus (ModuleSheaf R X)}
    {D D' : CochainComplex.Plus (ModuleSheaf S X)}
    {p : SourceLinearSheafComparison X f C D}
    {q : SourceLinearSheafComparison X f C' D'}
    (κ : PseudoMorphism.Hom p q) (a : C ⟶ C') (b : D ⟶ D')
    (hs : κ.source = a) (ht : κ.target = (restrictPlusFunctor X f).map b) (n : ℤ) :
    (ModuleCat.extendScalars f).map ((hypercohomologyComparisonFunctor X R n).map a) ≫
        sourceLinearSheafHypercohomologyMate X f hf q n =
      sourceLinearSheafHypercohomologyMate X f hf p n ≫
        (hypercohomologyComparisonFunctor X S n).map b := by
  let H := hypercohomologyComparisonFunctor X R n
  let adj := ModuleCat.extendRestrictScalarsAdj f
  have hr := κ.realize_square H (hypercohomologyComparisonFunctor_inverts X R n)
  rw [hs, ht] at hr
  have hn := flatRestrictHypercohomologyIso_naturality X f hf b n
  change H.map ((restrictPlusFunctor X f).map b) ≫
    (flatRestrictHypercohomologyIso X f hf D' n).hom =
    (flatRestrictHypercohomologyIso X f hf D n).hom ≫
      (ModuleCat.restrictScalars f).map ((hypercohomologyComparisonFunctor X S n).map b) at hn
  have hcore : H.map a ≫ (q.realize H (hypercohomologyComparisonFunctor_inverts X R n) ≫
      (flatRestrictHypercohomologyIso X f hf D' n).hom) =
    (p.realize H (hypercohomologyComparisonFunctor_inverts X R n) ≫
      (flatRestrictHypercohomologyIso X f hf D n).hom) ≫
      (ModuleCat.restrictScalars f).map ((hypercohomologyComparisonFunctor X S n).map b) := by
    rw [← Category.assoc, hr, Category.assoc, hn, ← Category.assoc]
  have h := congrArg (fun t => (adj.homEquiv _ _).symm t) hcore
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm] at h
  exact h
end CodexAIGC.MixedHodge.NativeSheafCoefficients

namespace CodexAIGC.MixedHodge
open CategoryTheory NativeSheafCoefficients NativeModuleSheaves NativeSheafFilteredComplexData
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {X : TopCat}

lemma NativeGeneralSheafHodgeComplex.Hom.scalarCohomology_square {m : ℤ}
    {H G : NativeGeneralSheafHodgeComplex R X m} (g : H.Hom G) (n : ℤ) :
    (ModuleCat.extendScalars (algebraMap R ℂ)).map
        ((hypercohomologyComparisonFunctor X R n).map g.source) ≫
      sourceLinearSheafHypercohomologyMate X (algebraMap R ℂ)
        (CanonicalRationalization.complex_algebraMap_flat R) G.comparison n =
    sourceLinearSheafHypercohomologyMate X (algebraMap R ℂ)
        (CanonicalRationalization.complex_algebraMap_flat R) H.comparison n ≫
      (hypercohomologyComparisonFunctor X ℂ n).map g.native :=
  sourceLinearSheafHypercohomologyMate_square X (algebraMap R ℂ)
    (CanonicalRationalization.complex_algebraMap_flat R) g.comparison g.source g.native
    g.comparison_source g.comparison_target n

lemma NativeGeneralSheafMixedHodgeComplex.Hom.firstScalarCohomology_square
    {H G : NativeGeneralSheafMixedHodgeComplex R X} (g : H.Hom G) (n : ℤ) :
    (ModuleCat.extendScalars (algebraMap R (CanonicalRationalization.Carrier R))).map
        ((hypercohomologyComparisonFunctor X R n).map g.source) ≫
      sourceLinearSheafHypercohomologyMate X
        (algebraMap R (CanonicalRationalization.Carrier R))
        (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R)
        G.firstComparison n =
    sourceLinearSheafHypercohomologyMate X
        (algebraMap R (CanonicalRationalization.Carrier R))
        (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R)
        H.firstComparison n ≫
      (hypercohomologyComparisonFunctor X (CanonicalRationalization.Carrier R) n).map
        (weightedPlusFunctor.map g.rationalized) :=
  sourceLinearSheafHypercohomologyMate_square X _
    (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R)
    g.firstComparison g.source (weightedPlusFunctor.map g.rationalized)
    g.first_source g.first_target n
end CodexAIGC.MixedHodge
