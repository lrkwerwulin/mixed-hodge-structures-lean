import CodexAIGCNativeGeneralSheafMixedHodgeMorphisms
import CodexAIGCComparisonMappingCone

/-! The cone comparisons use the actual diagonal cone map at every
vertex of the two input comparison diagrams, including inverse arrows. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafConeComparisons
open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients
open NativeSheafFilteredComplexData

def forgetPlus (K : Type) [CommRing K] (X : TopCat) :
    CochainComplex.Plus (ModuleSheaf K X) ⥤ CochainComplex (ModuleSheaf K X) ℤ where
  obj C := C.obj
  map f := f.hom

def forgetWeighted (K : Type) [CommRing K] (X : TopCat) :
    BoundedFiltered K X ⥤ CochainComplex (ModuleSheaf K X) ℤ :=
  NativeSheafFilteredComplexData.forgetWeighted K X ⋙ BoundedCochain.forget _

theorem forgetWeighted_quasiIso (K : Type) [CommRing K] (X : TopCat)
    {C D : BoundedFiltered K X} (f : C ⟶ D) (hf : FilteredQuasiIso K X f) :
    QuasiIso ((forgetWeighted K X).map f) := by
  sorry

local instance (K : Type) [CommRing K] (X : TopCat) :
    (cochainQuasiIso (C := ModuleSheaf K X)).RespectsIso := by
  sorry

def unfilteredFirst {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
    {X : TopCat} (A : NativeGeneralSheafMixedHodgeComplex R X) :=
  A.firstComparison.map (V := cochainQuasiIso) (forgetPlus R X) (fun _ hf => hf)

def unfilteredSecond {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
    {X : TopCat} (A : NativeGeneralSheafMixedHodgeComplex R X) :=
  A.secondComparison.map (V := cochainQuasiIso) (forgetWeighted (CanonicalRationalization.Carrier R) X)
    (fun {_ _} u hu => forgetWeighted_quasiIso _ X u hu)

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {X : TopCat} {A B : NativeGeneralSheafMixedHodgeComplex R X}
  (f : NativeGeneralSheafMixedHodgeComplex.Hom A B)

def firstConeComparison : PseudoMorphism cochainQuasiIso
    (CochainComplex.mappingCone f.source.hom)
    ((restrictComplex X (algebraMap R (CanonicalRationalization.Carrier R))).obj
      (CochainComplex.mappingCone f.rationalized.chainMap)) := by
  let h := f.firstComparison.map (V := cochainQuasiIso) (forgetPlus R X) (fun _ hf => hf)
  let p := h.mappingCones
  have hs : h.source = f.source.hom := by
    change f.firstComparison.source.hom = f.source.hom
    rw [f.first_source]
  have ht : h.target = (restrictComplex X (algebraMap R (CanonicalRationalization.Carrier R))).map
      f.rationalized.chainMap := by
    change f.firstComparison.target.hom = _
    rw [f.first_target]
    rfl
  let es := eqToIso (congrArg (fun u => CochainComplex.mappingCone u) hs.symm)
  let et := eqToIso (congrArg (fun u => CochainComplex.mappingCone u) ht) ≪≫
    (CochainComplex.mappingCone.mapHomologicalComplexIso f.rationalized.chainMap
      (restrict X (algebraMap R (CanonicalRationalization.Carrier R)))).symm
  let q := p.retargetIso et
  exact ⟨q.intermediate, es.hom ≫ q.first, q.shape, q.tail⟩

def secondConeComparison : PseudoMorphism cochainQuasiIso
    (CochainComplex.mappingCone f.rationalized.chainMap)
    ((restrictComplex X (algebraMap (CanonicalRationalization.Carrier R) ℂ)).obj
      (CochainComplex.mappingCone f.native.weighted.chainMap)) := by
  let h := f.secondComparison.map (V := cochainQuasiIso) (forgetWeighted (CanonicalRationalization.Carrier R) X)
    (fun {_ _} u hu => forgetWeighted_quasiIso _ X u hu)
  let p := h.mappingCones
  have hs : h.source = f.rationalized.chainMap := by
    change f.secondComparison.source.chainMap = f.rationalized.chainMap
    rw [f.second_source]
  have ht : h.target = (restrictComplex X (algebraMap (CanonicalRationalization.Carrier R) ℂ)).map
      f.native.weighted.chainMap := by
    change f.secondComparison.target.chainMap = _
    rw [f.second_target]
    rfl
  let es := eqToIso (congrArg (fun u => CochainComplex.mappingCone u) hs.symm)
  let et := eqToIso (congrArg (fun u => CochainComplex.mappingCone u) ht) ≪≫
    (CochainComplex.mappingCone.mapHomologicalComplexIso f.native.weighted.chainMap
      (restrict X (algebraMap (CanonicalRationalization.Carrier R) ℂ))).symm
  let q := p.retargetIso et
  exact ⟨q.intermediate, es.hom ≫ q.first, q.shape, q.tail⟩

def localized {K : Type} [CommRing K] {Y : TopCat}
    {C D : CochainComplex (ModuleSheaf K Y) ℤ}
    (p : PseudoMorphism cochainQuasiIso C D) :=
  p.realize cochainQuasiIso.Q (Localization.inverts _ _)

end CodexAIGC.MixedHodge.NativeSheafConeComparisons
