import CodexAIGCNativeGeneralSheafHodgeCohomology
import CodexAIGCNativeSheafTateDerivedGlobalSections
import CodexAIGCNativeSheafTateFiltrationShift
import CodexAIGCNativeSheafTatePeriod
import CodexAIGCNativeFilteredTateReindex
import CodexAIGCIntegerBoundedTateTensor
import CodexAIGCComparisonAppendArrow
import CodexAIGCPetersSteenbrinkCh02RealSubringHodgeComplex

/-! The literal Tate tensor of a pure Hodge complex, with its Hodge
filtration reindexed and its comparison scaled by the actual Tate period. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients
open NativeSheafFilteredComplexData

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable {X : TopCat} {m : ℤ}

private def sheafHodgeTateFiltration (C : SingleFilteredSheafComplex (X := X)) (k : ℤ) :
    SingleFilteredSheafComplex (X := X) :=
  ⟨C.source, C.hodge.shift k⟩

/-- Under the actual lattice basis on the source, the comparison appends
multiplication by the Tate period on the complex carrier. -/
private def sheafTateComparisonFrom {C : CochainComplex.Plus (ModuleSheaf R X)}
    {E : CochainComplex.Plus (ModuleSheaf ℂ X)}
    (p : SourceLinearSheafComparison X (algebraMap R ℂ) C E) (k : ℤ) :
    SourceLinearSheafComparison X (algebraMap R ℂ)
      ((NativeSheafIntegerTate.boundedComplexFunctor R X k).obj C) E := by
  let f := algebraMap R ℂ
  let i := NativeSheafIntegerTate.boundedBasisIso R X k C
  let q : SourceLinearSheafComparison X f
      ((NativeSheafIntegerTate.boundedComplexFunctor R X k).obj C) E :=
    ⟨p.intermediate, i.hom ≫ p.first, p.shape, p.tail⟩
  let g : restrictPlus X f E ≅ restrictPlus X f E :=
    ObjectProperty.isoMk _ ((restrictComplex X f).mapIso
      (NativeSheafTatePeriod.complexIso X E.obj k))
  exact q.postcompose g.hom (by
    change QuasiIso g.hom.hom
    infer_instance)

def sheafHodgeTateComparison (H : NativeGeneralSheafHodgeComplex R X m) (k : ℤ) :
    SourceLinearSheafComparison X (algebraMap R ℂ)
      ((NativeSheafIntegerTate.boundedComplexFunctor R X k).obj H.source) H.native.source :=
  sheafTateComparisonFrom H.comparison k

/-- Lemma-Definition 2.35(1) on sheaves. The integral lattice tensor is
taken on the original coefficient complex, so it retains torsion. -/
def tateSheafHodgeComplex (H : NativeGeneralSheafHodgeComplex R X m) (k : ℤ) :
    NativeGeneralSheafHodgeComplex R X (m-2*k) where
  source := (NativeSheafIntegerTate.boundedComplexFunctor R X k).obj H.source
  native := sheafHodgeTateFiltration H.native k
  comparison := sheafHodgeTateComparison H k
  comparison_sheaf_iso := by sorry
  comparison_induced_structure := by sorry
  cohomology_finite n := by
    letI := H.cohomology_finite n
    exact Module.Finite.equiv (((hypercohomologyComparisonFunctor X R n).mapIso
      (NativeSheafIntegerTate.boundedBasisIso R X k H.source)).symm.toLinearEquiv)
  differential_strict := by sorry
  cohomology_pure := by sorry

/-- The underlying hypercohomology identification is the canonical
rank-one tensor comparison on the original coefficients. -/
def tateSheafHypercohomologyIso (H : NativeGeneralSheafHodgeComplex R X m) (k n : ℤ) :
    (hypercohomologyComparisonFunctor X R n).obj (tateSheafHodgeComplex H k).source ≅
      (IntegerTateTensor.moduleFunctor R k).obj
        ((hypercohomologyComparisonFunctor X R n).obj H.source) :=
  NativeSheafIntegerTate.derivedTateHypercohomologyIso R X k H.source n

/-- The Hodge filtration on complex hypercohomology is reindexed by k. -/
theorem tateSheafHypercohomology_filtration (H : NativeGeneralSheafHodgeComplex R X m)
    (k n p : ℤ) :
    ((tateSheafHodgeComplex H k).native.hypercohomologyHodge n).step p =
      (H.native.hypercohomologyHodge n).step (p+k) := rfl

/-- The same comparison on ordinary coefficient complexes. -/
private def tateComparisonFrom {C : BoundedCochain (ModuleCat R)} {D : BoundedCochain (ModuleCat ℂ)}
    (p : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) C D) (k : ℤ) :
    SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ)
      (IntegerTateTensor.bounded R k C) D := by
  let f := algebraMap R ℂ
  let i := IntegerTateTensor.boundedBasisIso R k C
  let q : SourceLinearCoefficientPseudoMorphism f (IntegerTateTensor.bounded R k C) D :=
    ⟨p.intermediate, i.hom ≫ p.first, p.shape, p.tail⟩
  let e : D ≅ D :=
    { hom := (TatePeriodAction.complexIso D.complex k).hom
      inv := (TatePeriodAction.complexIso D.complex k).inv
      hom_inv_id := (TatePeriodAction.complexIso D.complex k).hom_inv_id
      inv_hom_id := (TatePeriodAction.complexIso D.complex k).inv_hom_id }
  let g := (restrictBoundedCochain f).mapIso e
  exact q.postcompose g.hom (by
    change QuasiIso ((BoundedCochain.forget (ModuleCat R)).map g.hom)
    infer_instance)

def hodgeTateComparison (H : GeneralCoefficientHodgeComplex R m) (k : ℤ) :
    SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ)
      (IntegerTateTensor.bounded R k H.source) H.native.toBounded :=
  tateComparisonFrom H.comparison k

/-- Lemma-Definition 2.35(1) for complexes on the point. -/
def tateHodgeComplex (H : GeneralCoefficientHodgeComplex R m) (k : ℤ) :
    GeneralCoefficientHodgeComplex R (m-2*k) where
  source := IntegerTateTensor.bounded R k H.source
  native := H.native.tateReindex k
  comparison := hodgeTateComparison H k
  differential_strict := H.native.tateReindex_differentialStrict k H.differential_strict
  comparison_iso := by sorry
  cohomology_finite n := by
    letI := H.cohomology_finite n
    let e : (IntegerTateTensor.bounded R k H.source).complex.homology n ≅
        H.source.complex.homology n :=
      (BoundedCochain.cohomologyFunctor (ModuleCat R) n).mapIso
        (IntegerTateTensor.boundedBasisIso R k H.source)
    exact Module.Finite.equiv e.symm.toLinearEquiv
  cohomology_pure := by sorry

/-- Lemma-Definition 2.35(1) over every Noetherian real subring. -/
def realSubringTateHodgeComplex (H : RealSubringHodgeComplex R m) (k : ℤ) :
    RealSubringHodgeComplex R (m-2*k) where
  source := IntegerTateTensor.bounded R k H.source
  native := H.native.tateReindex k
  comparison := tateComparisonFrom H.comparison k
  differential_strict := H.native.tateReindex_differentialStrict k H.differential_strict
  comparison_iso := by sorry
  cohomology_finite n := by
    letI := H.cohomology_finite n
    let e : (IntegerTateTensor.bounded R k H.source).complex.homology n ≅
        H.source.complex.homology n :=
      (BoundedCochain.cohomologyFunctor (ModuleCat R) n).mapIso
        (IntegerTateTensor.boundedBasisIso R k H.source)
    exact Module.Finite.equiv e.symm.toLinearEquiv
  cohomology_pure := by sorry

def realSubringTateSheafHodgeComplex (H : RealSubringSheafHodgeComplex R X m) (k : ℤ) :
    RealSubringSheafHodgeComplex R X (m-2*k) where
  source := (NativeSheafIntegerTate.boundedComplexFunctor R X k).obj H.source
  native := sheafHodgeTateFiltration H.native k
  comparison := sheafTateComparisonFrom H.comparison k
  comparison_iso := by sorry
  comparison_cohomology := by sorry
  cohomology_finite n := by
    letI := H.cohomology_finite n
    exact Module.Finite.equiv (((hypercohomologyComparisonFunctor X R n).mapIso
      (NativeSheafIntegerTate.boundedBasisIso R X k H.source)).symm.toLinearEquiv)
  differential_strict := by sorry
  cohomology_pure := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
