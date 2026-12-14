import CodexAIGCCoefficientHodgeTensorMorphisms
import CodexAIGCCoefficientPureGrothendieckGroup
import Mathlib.RingTheory.Flat.Basic

/-! Actual tensor functors in the full coefficient Hodge category.
Over a coefficient field, actual short exactness is preserved in both tensor
arguments. The field hypothesis is explicit; no flatness of an arbitrary
retained torsion module is asserted. -/
noncomputable section
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable {R : Type*} [CommRing R] [Algebra R ℝ]

namespace CoefficientHodgeCat

def tensorObject (X Y : CoefficientHodgeCat.{u} R) : CoefficientHodgeCat.{u} R where
  carrier := ModuleCat.of R (X.carrier ⊗[R] Y.carrier)
  hodge := X.hodge.tensor Y.hodge

def tensorLeftFunctor (T : CoefficientHodgeCat.{u} R) :
    CoefficientHodgeCat.{u} R ⥤ CoefficientHodgeCat.{u} R where
  obj X := tensorObject T X
  map f := (CoefficientHodgeMorphism.id T.hodge).tensor f
  map_id X := by
    apply CoefficientHodgeMorphism.linear_ext
    exact TensorProduct.map_id
  map_comp f g := by
    apply CoefficientHodgeMorphism.linear_ext
    change TensorProduct.map LinearMap.id (g.linear.comp f.linear) =
      (TensorProduct.map LinearMap.id g.linear).comp (TensorProduct.map LinearMap.id f.linear)
    simpa only [LinearMap.id_comp] using
      TensorProduct.map_comp LinearMap.id g.linear LinearMap.id f.linear

def tensorRightFunctor (T : CoefficientHodgeCat.{u} R) :
    CoefficientHodgeCat.{u} R ⥤ CoefficientHodgeCat.{u} R where
  obj X := tensorObject X T
  map f := f.tensor (CoefficientHodgeMorphism.id T.hodge)
  map_id X := by
    apply CoefficientHodgeMorphism.linear_ext
    exact TensorProduct.map_id
  map_comp f g := by
    apply CoefficientHodgeMorphism.linear_ext
    change TensorProduct.map (g.linear.comp f.linear) LinearMap.id =
      (TensorProduct.map g.linear LinearMap.id).comp (TensorProduct.map f.linear LinearMap.id)
    simpa only [LinearMap.id_comp] using
      TensorProduct.map_comp g.linear LinearMap.id f.linear LinearMap.id

end CoefficientHodgeCat

namespace CoefficientHodgeCat.ShortExactData
variable {K : Type*} [Field K] [Algebra K ℝ]
  {X Y Z : CoefficientHodgeCat.{u} K} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem tensorLeft (h : ShortExactData K f g) (T : CoefficientHodgeCat.{u} K) :
    ShortExactData K ((tensorLeftFunctor T).map f) ((tensorLeftFunctor T).map g) where
  injective := Module.Flat.lTensor_preserves_injective_linearMap f.linear h.injective
  exact := Module.Flat.lTensor_exact T.carrier h.exact
  surjective := LinearMap.lTensor_surjective T.carrier h.surjective

theorem tensorRight (h : ShortExactData K f g) (T : CoefficientHodgeCat.{u} K) :
    ShortExactData K ((tensorRightFunctor T).map f) ((tensorRightFunctor T).map g) where
  injective := Module.Flat.rTensor_preserves_injective_linearMap f.linear h.injective
  exact := Module.Flat.rTensor_exact T.carrier h.exact
  surjective := LinearMap.rTensor_surjective T.carrier h.surjective

end CoefficientHodgeCat.ShortExactData
end CodexAIGC.MixedHodge
