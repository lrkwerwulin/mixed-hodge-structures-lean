import CodexAIGCRationalPolarizationProducts
import Mathlib.CategoryTheory.Abelian.Subcategory

/-! The actual full category of polarizable rational pure Hodge structures is abelian. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits
variable (k : ℤ)

instance : (isPolarizablePureObject.{u} k).ContainsZero where
  exists_zero := ⟨PureHodgeCat.zeroObject k, PureHodgeCat.zeroObjectIsZero k,
    ⟨RationalPolarization.zero k⟩⟩

instance : (isPolarizablePureObject.{u} k).IsClosedUnderSubobjects where
  prop_of_mono f _ hY := by
    obtain ⟨P⟩ := hY
    exact ⟨P.restrict f (PureHodgeCat.linear_injective_of_mono f)⟩

instance : (isPolarizablePureObject.{u} k).IsClosedUnderQuotients where
  prop_of_epi f _ hX := by
    obtain ⟨P⟩ := hX
    let s := P.epiSection f (PureHodgeCat.linear_surjective_of_epi f)
    have hs : Function.Injective s.linear := by
      have he : f.linear.comp s.linear = LinearMap.id :=
        congrArg PureHodgeMorphism.linear (P.comp_epiSection f (PureHodgeCat.linear_surjective_of_epi f))
      intro x y hxy
      have hh := congrArg f.linear hxy
      have hx := congrArg (fun t => t x) he
      have hy := congrArg (fun t => t y) he
      exact hx.symm.trans (hh.trans hy)
    exact ⟨P.restrict s hs⟩

instance : (isPolarizablePureObject.{u} k).IsClosedUnderBinaryProducts := by
  apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨F,hF⟩
  let X := F.obj ⟨WalkingPair.left⟩
  let Y := F.obj ⟨WalkingPair.right⟩
  obtain ⟨P⟩ := hF ⟨WalkingPair.left⟩
  obtain ⟨Q⟩ := hF ⟨WalkingPair.right⟩
  let e : limit F ≅ PureHodgeCat.productObject X Y :=
    (HasLimit.isoOfNatIso (diagramIsoPair F)).trans
      (IsLimit.conePointUniqueUpToIso (limit.isLimit (pair X Y))
        (PureHodgeCat.productFanIsLimit X Y))
  exact (isPolarizablePureObject k).prop_of_iso e.symm ⟨P.product Q⟩

instance : (isPolarizablePureObject.{u} k).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- All abelian-category fields follow from actual polarizations and the established full-category closures. -/
instance : Abelian (PolarizablePureHodgeCat.{u} k) := inferInstanceAs
  (Abelian (isPolarizablePureObject.{u} k).FullSubcategory)

end CodexAIGC.MixedHodge