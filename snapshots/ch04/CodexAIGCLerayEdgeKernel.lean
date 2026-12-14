import CodexAIGCDerivedEvaluationKernel
import CodexAIGCOrdinaryOpenCohomologyNormalization

/-! The kernel formula for the actual Leray edge, with the whole-open
sheafification unit and the original derived direct image comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LerayEdgeKernel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
open DerivedEvaluationHomology

variable {S T : TopCat} (f : S ⟶ T)

private abbrev D := derivedDirectImagePlus ℚ f (constantPlus ℚ S)

private theorem arrow_square (n : ℤ) :
    letI : (D f).obj.IsKInjective := derivedDirectImage_isKInjective ℚ f (constantPlus ℚ S)
    (derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) n).hom ≫
      lerayEdge ℚ f n ≫ ((V ℚ T).mapIso (canonicalDirectImageCohomologyIso ℚ f n)).hom =
    edge ℚ T (D f) (D f).obj (𝟙 _) n := by
  letI : (D f).obj.IsKInjective := derivedDirectImage_isKInjective ℚ f (constantPlus ℚ S)
  let C := constantPlus ℚ S
  let j := (Opens.comap f.hom (⊤ : Opens T)).inclusion'
  let a := (derivedDirectImageHyperIso ℚ f C n).hom
  let c := ((V ℚ T).mapIso (canonicalDirectImageCohomologyIso ℚ f n)).hom
  let v := (localDirectImageCohomologyUnit ℚ f n).app (op ⊤)
  let d := evaluationHomologyComparison ℚ T ⊤ (D f).obj n
  let h := (localDirectImageInjectiveIso ℚ f ⊤ n).hom
  have hc : v ≫ c = h ≫ d := EvaluationHomologyNaturality.directImage_unit ℚ T ⊤ f n
  change a ≫ (ordinaryContinuousPullback ℚ j n ≫ v) ≫ c =
    edge ℚ T (D f) (D f).obj (𝟙 _) n
  have hs : a ≫ ordinaryContinuousPullback ℚ j n ≫ h =
      (computedIso ℚ T (D f) (D f).obj (𝟙 _) n).hom :=
    OrdinaryOpenCohomologyNormalization.directImageTop ℚ f n
  calc
    _ = (a ≫ ordinaryContinuousPullback ℚ j n ≫ h) ≫ d := by
      simp only [Category.assoc, hc]
    _ = _ := by
      rw [hs]
      unfold edge
      simp only [homologyMap_id, IsIso.inv_id, CategoryTheory.Functor.map_id, Category.comp_id, d]

theorem image_eq_kernel (n : ℤ) :
    (hypercohomologyImage (D f) ((canonicalWeight (D f).obj).step (n-1)) n).map
      (derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) n).hom.hom =
      LinearMap.ker (lerayEdge ℚ f n).hom := by
  letI : (D f).obj.IsKInjective := derivedDirectImage_isKInjective ℚ f (constantPlus ℚ S)
  let a := derivedDirectImageHyperIso ℚ f (constantPlus ℚ S) n
  let c := (V ℚ T).mapIso (canonicalDirectImageCohomologyIso ℚ f n)
  let v := lerayEdge ℚ f n
  let u := edge ℚ T (D f) (D f).obj (𝟙 _) n
  have h : a.hom ≫ v ≫ c.hom = u := arrow_square f n
  have hs : hypercohomologyImage (D f) ((canonicalWeight (D f).obj).step (n-1)) n =
      LinearMap.ker u.hom :=
    DerivedEvaluationHomology.edge_kernel ℚ T (D f) (D f).obj (𝟙 _) n
  rw [hs]
  ext x
  rw [Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply c.toLinearEquiv.injective
    change c.hom (v (a.hom y)) = c.hom 0
    change u y = 0 at hy
    rw [map_zero]
    exact (ConcreteCategory.congr_hom h y).trans hy
  · intro hx
    refine ⟨a.inv x, ?_, ?_⟩
    · change u (a.inv x) = 0
      rw [← h]
      have he : a.hom (a.inv x) = x := ConcreteCategory.congr_hom a.inv_hom_id x
      change c.hom (v (a.hom (a.inv x))) = 0
      rw [he]
      change v x = 0 at hx
      rw [hx]
      exact c.hom.hom.map_zero
    · exact ConcreteCategory.congr_hom a.inv_hom_id x

end CodexAIGC.LerayEdgeKernel

#print axioms CodexAIGC.LerayEdgeKernel.image_eq_kernel
