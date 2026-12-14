import CodexAIGCRelativeHypercohomologyExactness
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import CodexAIGCEmbeddingUnitStalk
import CodexAIGCPetersSteenbrinkCh04Sec05FixedPart
import CodexAIGCPetersSteenbrinkCh04LefschetzGeometry
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import CodexAIGCRelativeConeProjection

/-! The actual relative cohomology construction and the unnumbered exact
sequence (IV-7). The source is (X,V), with V=f^{-1}U, correcting the printed
(X,U). The relative-to-absolute map is the concrete cone projection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

def relativeConstantPlus (R : Type) [CommRing R] {V X : TopCat} (j : V ⟶ X) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨(CochainComplex.shiftFunctor (ModuleSheaf R X) (-1)).obj
    (CochainComplex.mappingCone (constantToDerivedDirectImage R j).hom), by
      obtain ⟨n, hn⟩ := derivedDirectImage_bounded R j (constantPlus R V)
      letI := hn
      letI : (derivedDirectImagePlus R j (constantPlus R V)).obj.IsStrictlyGE n := hn
      letI : (constantPlus R X).obj.IsStrictlyGE 0 := by
        exact inferInstanceAs (CochainComplex.IsStrictlyGE
          ((HomologicalComplex.single (ModuleSheaf R X) (.up ℤ) 0).obj
            (constantSheaf R X)) 0)
      let K := CochainComplex.mappingCone (constantToDerivedDirectImage R j).hom
      letI : K.IsStrictlyGE (min (-1) n) :=
        CochainComplex.isStrictlyGE_mappingCone (constantToDerivedDirectImage R j).hom
          0 n (min (-1) n) (by omega) (by omega)
      exact ⟨min (-1) n + 1,
        K.isStrictlyGE_shift (min (-1) n) (-1) (min (-1) n+1) (by omega)⟩⟩

def relativeToAbsoluteComplex (R : Type) [CommRing R] {V X : TopCat} (j : V ⟶ X) :
    (relativeConstantPlus R j).obj ⟶ constantComplex R X :=
  CochainComplex.ofHom (fun n =>
    ((CochainComplex.mappingCone (constantToDerivedDirectImage R j).hom).shiftFunctorObjXIso
      (-1) n (n-1) (by omega)).hom ≫
    HomologicalComplex.homotopyCofiber.fstX (constantToDerivedDirectImage R j).hom
      (n-1) n (by dsimp; omega)) (by
        intro n
        have h := (CodexAIGC.RelativeConeProjection.projection
          (constantToDerivedDirectImage R j).hom).comm n (n+1)
        simp only [CodexAIGC.RelativeConeProjection.projection_f] at h
        exact h)

def relativeCohomology (R : Type) [CommRing R] {V X : TopCat}
    (j : V ⟶ X) (k : ℤ) : ModuleCat R :=
  hypercohomology R X (relativeConstantPlus R j) k

def relativeToAbsolute (R : Type) [CommRing R] {V X : TopCat}
    (j : V ⟶ X) (k : ℤ) :
    relativeCohomology R j k ⟶ ordinaryCohomology R X k :=
  (hypercohomologyComparisonFunctor X R k).map ⟨relativeToAbsoluteComplex R j⟩

theorem relative_exact_restriction (R : Type) [CommRing R] {V X : TopCat}
    (j : V ⟶ X) (k : ℤ) :
    LinearMap.range (relativeToAbsolute R j k).hom =
      LinearMap.ker (ordinaryContinuousPullback R j k).hom := by
  let f := constantToDerivedDirectImage R j
  let H := hypercohomologyComparisonFunctor X R k
  let u := H.map (RelativeConeReplacement.toSource R X f)
  let v := H.map f
  let e := derivedDirectImageHyperIso R j (constantPlus R V) k
  have hp' : RelativeConeReplacement.toSource R X f =
      (⟨relativeToAbsoluteComplex R j⟩ : relativeConstantPlus R j ⟶ constantPlus R X) := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    exact RelativeConeProjection.projection_f f.hom n
  have hp : u = relativeToAbsolute R j k := congrArg H.map hp'
  obtain ⟨hz,he⟩ := RelativeHypercohomologyExactness.exact R X f k
  have hr : LinearMap.range u.hom = LinearMap.ker v.hom := he.moduleCat_range_eq_ker
  have hk : LinearMap.ker (ordinaryContinuousPullback R j k).hom = LinearMap.ker v.hom := by
    ext x
    change e.hom.hom (v.hom x)=0 ↔ v.hom x=0
    constructor
    · intro hx
      apply e.toLinearEquiv.injective
      exact hx.trans (map_zero e.hom.hom).symm
    · intro hx
      rw [hx,map_zero]
  exact (congrArg (fun m => LinearMap.range m.hom) hp.symm).trans (hr.trans hk.symm)

structure RegularOpenFamily {X S : ProjectiveVariety}
    (f : VarietyMorphism X.variety S.variety) where
  openSet : Opens S.variety.analytic.space
  finiteComplement : ((openSet : Set S.variety.analytic.space)ᶜ).Finite
  base : OpenVarietyModel S.variety openSet
  total : OpenVarietyModel X.variety (Opens.comap f.analyticMap.hom openSet)
  map : VarietyMorphism total.variety base.variety
  algebraicSquare : total.inclusion.algebraic ≫ f.algebraic =
    map.algebraic ≫ base.inclusion.algebraic
  analyticSquare : total.inclusion.analyticMap ≫ f.analyticMap =
    map.analyticMap ≫ base.inclusion.analyticMap
  smoothProjective : SmoothProjectiveMorphism map

theorem exists_regularOpenFamily (X S : ProjectiveVariety)
    (hS : S.variety.analytic.dimension=1) (f : VarietyMorphism X.variety S.variety) :
    Nonempty (RegularOpenFamily f) := by sorry

def regularAdjunction {X S : ProjectiveVariety}
    (f : VarietyMorphism X.variety S.variety) (R : RegularOpenFamily f) (k : ℤ) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℚ)
    R.base.inclusion.analyticMap).unit.app
      (localDirectImageCohomologySheaf ℚ f.analyticMap k)

def regularAdjunctionGlobal {X S : ProjectiveVariety}
    (f : VarietyMorphism X.variety S.variety) (R : RegularOpenFamily f) (k : ℤ) :=
  (regularAdjunction f R k).hom.app (op ⊤)

theorem regularAdjunction_kernel_support {X S : ProjectiveVariety}
    (f : VarietyMorphism X.variety S.variety) (R : RegularOpenFamily f) (k : ℤ)
    (s : S.variety.analytic.space) (hs : s ∈ R.openSet) :
    IsZero (moduleSheafStalk ℚ (kernel (regularAdjunction f R k)) s) := by
  let e := R.base.analyticEquiv
  let j := R.base.inclusion.analyticMap
  have hj : Topology.IsInducing j := by
    change Topology.IsInducing (fun x => R.base.inclusion.analyticMap x)
    have hm : (fun x => R.base.inclusion.analyticMap x) =
        (fun x => (e x).val) := funext R.base.inclusion_eq
    rw [hm]
    exact Topology.IsInducing.subtypeVal.comp e.isInducing
  let y := e.symm ⟨s,hs⟩
  have hy : j y = s :=
    (R.base.inclusion_eq y).trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨s,hs⟩))
  have hz := CodexAIGC.EmbeddingUnitStalk.kernel_zero ℚ j hj
    (localDirectImageCohomologySheaf ℚ f.analyticMap k) y
  change IsZero ((TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) s).obj
    (kernel ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℚ) j).unit.app
      (localDirectImageCohomologySheaf ℚ f.analyticMap k))).obj)
  simpa only [hy] using hz

/-- The canonical open-base-change/global-sections comparison, normalized by
the actual two edge maps and ordinary restriction to V. -/
theorem regularAdjunction_edge_square {X S : ProjectiveVariety}
    (f : VarietyMorphism X.variety S.variety) (R : RegularOpenFamily f) (k : ℤ) :
    ∃ e : ((TopCat.Sheaf.pushforward (ModuleCat ℚ) R.base.inclusion.analyticMap).obj
      ((TopCat.Sheaf.pullback (ModuleCat ℚ) R.base.inclusion.analyticMap).obj
        (localDirectImageCohomologySheaf ℚ f.analyticMap k))).obj.obj (op ⊤) ≅
      (localDirectImageCohomologySheaf ℚ R.map.analyticMap k).obj.obj (op ⊤),
      lerayEdge ℚ f.analyticMap k ≫ regularAdjunctionGlobal f R k ≫ e.hom =
        ordinaryContinuousPullback ℚ R.total.inclusion.analyticMap k ≫
          lerayEdge ℚ R.map.analyticMap k := by sorry

/-- (IV-7), with the correct pair (X,V), as equality of the actual image
and kernel in H^0(S,R^k f_*Q). No direct-sum splitting is assumed. -/
theorem formula_IV_7 (X S : ProjectiveVariety)
    (hS : S.variety.analytic.dimension=1) (f : VarietyMorphism X.variety S.variety)
    (R : RegularOpenFamily f) (k : ℤ) :
    LinearMap.range
      ((relativeToAbsolute ℚ R.total.inclusion.analyticMap k ≫
        lerayEdge ℚ f.analyticMap k).hom) =
      LinearMap.ker (regularAdjunctionGlobal f R k).hom := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
