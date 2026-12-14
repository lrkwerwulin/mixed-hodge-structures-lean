import CodexAIGCNativeGeneralSheafHodgeComplex
import CodexAIGCComparisonAppendArrow
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import CodexAIGCPetersSteenbrinkCh02RealSubringHodgeComplex

/-! Lemma-Definition 2.35(2): cohomological translation, with the signed
differential, translated Hodge subcomplexes and translated comparison. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Comparison
open NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable {X : TopCat} {m : ℤ}

private def shiftBounded (A : Type*) [Category A] [Abelian A] (r : ℤ) :
    BoundedCochain A ⥤ BoundedCochain A where
  obj C := ⟨(CochainComplex.shiftFunctor A r).obj C.complex, by
    obtain ⟨n, hn⟩ := C.boundedBelow
    letI := hn
    exact ⟨n-r, C.complex.isStrictlyGE_shift n r (n-r) (by omega)⟩⟩
  map f := (CochainComplex.shiftFunctor A r).map f
  map_id C := (CochainComplex.shiftFunctor A r).map_id C.complex
  map_comp f g := (CochainComplex.shiftFunctor A r).map_comp f g

private def shiftNative (C : NativeFilteredCochain ℂ) (r : ℤ) : NativeFilteredCochain ℂ where
  complex := ((shiftBounded (ModuleCat ℂ) r).obj C.toBounded).complex
  boundedBelow := ((shiftBounded (ModuleCat ℂ) r).obj C.toBounded).boundedBelow
  filtration i := C.filtration (i+r)
  filtration_preserves := by
    sorry

/-- The translated zigzag, followed by the natural identification of
shifting and restricting the coefficients on the complex endpoint. -/
private def shiftComparisonFrom {C : BoundedCochain (ModuleCat R)} {D : NativeFilteredCochain ℂ}
    (α : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) C D.toBounded) (r : ℤ) :
    SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ)
      ((shiftBounded (ModuleCat R) r).obj C) (shiftNative D r).toBounded := by
  let f := algebraMap R ℂ
  let G := (ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)
  let e := (G.commShiftIso r).app D.complex
  let E : (shiftBounded (ModuleCat R) r).obj ((restrictBoundedCochain f).obj D.toBounded) ≅
      (restrictBoundedCochain f).obj (shiftNative D r).toBounded :=
    { hom := e.inv, inv := e.hom, hom_inv_id := e.inv_hom_id, inv_hom_id := e.hom_inv_id }
  let p := α.map (V := BoundedCochain.quasiIso (ModuleCat R))
    (shiftBounded (ModuleCat R) r)
    (fun g hg => by
      change QuasiIso ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat R) ℤ) r).map g)
      letI : QuasiIso g := hg
      infer_instance)
  exact p.postcompose E.hom (by
    change QuasiIso e.inv
    infer_instance)

def shiftedHodgeComparison (H : GeneralCoefficientHodgeComplex R m) (r : ℤ) :
    SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ)
      ((shiftBounded (ModuleCat R) r).obj H.source) (shiftNative H.native r).toBounded :=
  shiftComparisonFrom (D := H.native) H.comparison r

/-- Lemma-Definition 2.35(2) for ordinary complexes. -/
def shiftedHodgeComplex (H : GeneralCoefficientHodgeComplex R m) (r : ℤ) :
    GeneralCoefficientHodgeComplex R (m+r) where
  source := (shiftBounded (ModuleCat R) r).obj H.source
  native := shiftNative H.native r
  comparison := shiftedHodgeComparison H r
  differential_strict := by sorry
  comparison_iso := by sorry
  cohomology_finite := by sorry
  cohomology_pure := by sorry

private def shiftPlusFunctor (S : Type) [CommRing S] (X : TopCat) (r : ℤ) :
    CochainComplex.Plus (ModuleSheaf S X) ⥤ CochainComplex.Plus (ModuleSheaf S X) where
  obj C := ⟨(CochainComplex.shiftFunctor (ModuleSheaf S X) r).obj C.obj, by
    obtain ⟨n, hn⟩ := C.property
    letI := hn
    exact ⟨n-r, C.obj.isStrictlyGE_shift n r (n-r) (by omega)⟩⟩
  map f := ObjectProperty.homMk ((CochainComplex.shiftFunctor (ModuleSheaf S X) r).map f.hom)
  map_id C := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.shiftFunctor (ModuleSheaf S X) r).map_id C.obj
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.shiftFunctor (ModuleSheaf S X) r).map_comp f.hom g.hom

private def shiftSheafNative (C : SingleFilteredSheafComplex (X := X))
    (r : ℤ) : SingleFilteredSheafComplex (X := X) where
  source := (shiftPlusFunctor ℂ X r).obj C.source
  hodge := {
    step p := imageSubobject ((CochainComplex.shiftFunctor (ModuleSheaf ℂ X) r).map
      (C.hodge.step p).arrow)
    antitone := by sorry
    degree_lower := by sorry
    degree_upper := by sorry }

/-- The translated zigzag on sheaves, with the same restriction–translation
identification as for ordinary complexes. -/
private def shiftSheafComparisonFrom {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : SingleFilteredSheafComplex (X := X)}
    (α : SourceLinearSheafComparison X (algebraMap R ℂ) C D.source) (r : ℤ) :
    SourceLinearSheafComparison X (algebraMap R ℂ)
      ((shiftPlusFunctor R X r).obj C) (shiftSheafNative D r).source := by
  let f := algebraMap R ℂ
  let F := shiftPlusFunctor R X r
  let G := (restrict X f).mapHomologicalComplex (.up ℤ)
  let e := (G.commShiftIso r).app D.source.obj
  let E : F.obj (restrictPlus X f D.source) ≅ restrictPlus X f (shiftSheafNative D r).source :=
    ObjectProperty.isoMk _ e.symm
  let p := α.map (V := CochainComplex.Plus.quasiIso (ModuleSheaf R X)) F (fun g hg => by
    change QuasiIso ((CategoryTheory.shiftFunctor (CochainComplex (ModuleSheaf R X) ℤ) r).map g.hom)
    letI : QuasiIso g.hom := hg
    infer_instance)
  exact p.postcompose E.hom (by
    change QuasiIso E.hom.hom
    infer_instance)

def shiftedSheafHodgeComparison (H : NativeGeneralSheafHodgeComplex R X m) (r : ℤ) :
    SourceLinearSheafComparison X (algebraMap R ℂ)
      ((shiftPlusFunctor R X r).obj H.source) (shiftSheafNative H.native r).source :=
  shiftSheafComparisonFrom (D := H.native) H.comparison r

/-- Lemma-Definition 2.35(2) for complexes of sheaves. -/
def shiftedSheafHodgeComplex (H : NativeGeneralSheafHodgeComplex R X m) (r : ℤ) :
    NativeGeneralSheafHodgeComplex R X (m+r) where
  source := (shiftPlusFunctor R X r).obj H.source
  native := shiftSheafNative H.native r
  comparison := shiftedSheafHodgeComparison H r
  comparison_sheaf_iso := by sorry
  comparison_induced_structure := by sorry
  cohomology_finite := by sorry
  differential_strict := by sorry
  cohomology_pure := by sorry

/-- Lemma-Definition 2.35(2) over every Noetherian real subring. -/
def realSubringShiftHodgeComplex (H : RealSubringHodgeComplex R m) (r : ℤ) :
    RealSubringHodgeComplex R (m+r) where
  source := (shiftBounded (ModuleCat R) r).obj H.source
  native := shiftNative H.native r
  comparison := shiftComparisonFrom (D := H.native) H.comparison r
  differential_strict := by sorry
  comparison_iso := by sorry
  cohomology_finite := by sorry
  cohomology_pure := by sorry

def realSubringShiftSheafHodgeComplex (H : RealSubringSheafHodgeComplex R X m) (r : ℤ) :
    RealSubringSheafHodgeComplex R X (m+r) where
  source := (shiftPlusFunctor R X r).obj H.source
  native := shiftSheafNative H.native r
  comparison := shiftSheafComparisonFrom (D := H.native) H.comparison r
  comparison_iso := by sorry
  comparison_cohomology := by sorry
  cohomology_finite := by sorry
  differential_strict := by sorry
  cohomology_pure := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
