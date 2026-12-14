import CodexAIGCNativeGodementQuotientFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Actual Godement point functors, their product, and the
actual quotient functor are additive. The product proof uses its genuine
evaluated limit; the quotient proof cancels its actual epimorphic projection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance skyscraper_additive (x : X) :
    (skyscraperSheafFunctor (C := ModuleCat.{u} R) x).Additive :=
  Functor.additive_of_preserves_binary_products _

instance pointFunctor_additive (x : X) : (pointFunctor R X x).Additive := by
  unfold pointFunctor
  infer_instance

instance degreeZeroFunctor_additive : (degreeZeroFunctor R X).Additive where
  map_add {A B} f g := by
    let ev := (evaluation (SheafCategory R X) (SheafCategory R X)).obj B
    have hp := isLimitOfPreserves ev
      (limit.isLimit (Discrete.functor (pointFunctor R X)))
    apply hp.hom_ext
    intro j
    cases j with
    | mk x =>
      change (degreeZeroFunctor R X).map (f+g) ≫ (projection R X x).app B =
        ((degreeZeroFunctor R X).map f + (degreeZeroFunctor R X).map g) ≫
          (projection R X x).app B
      rw [Preadditive.add_comp, (projection R X x).naturality (f+g),
        (projection R X x).naturality f, (projection R X x).naturality g,
        CategoryTheory.Functor.map_add, Preadditive.comp_add]

instance quotientFunctor_additive : (quotientFunctor R X).Additive where
  map_add {A B} f g := by
    apply (cancel_epi ((quotientProjection R X).app A)).mp
    rw [Preadditive.comp_add, ← (quotientProjection R X).naturality (f+g),
      ← (quotientProjection R X).naturality f, ← (quotientProjection R X).naturality g,
      CategoryTheory.Functor.map_add, Preadditive.add_comp]

end CodexAIGC.MixedHodge.NativeGodement
