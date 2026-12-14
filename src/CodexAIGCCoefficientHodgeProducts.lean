import CodexAIGCCoefficientHodgeUniversal
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

noncomputable section
universe u
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CoefficientHodgeCat
open CategoryTheory CategoryTheory.Limits
variable (R : Type*) [CommRing R] [Algebra R ℝ]

def realObject (X : CoefficientHodgeCat.{u} R) : RealHodgeCat.{u} where
  carrier := ModuleCat.of ℝ (CoefficientRealification.Carrier R X.carrier)
  hodge := X.hodge.realHodge

abbrev productRealEquiv (X Y : CoefficientHodgeCat.{u} R) :
    CoefficientRealification.Carrier R (X.carrier × Y.carrier) ≃ₗ[ℝ]
      CoefficientRealification.Carrier R X.carrier × CoefficientRealification.Carrier R Y.carrier :=
  TensorProduct.prodRight R ℝ ℝ X.carrier Y.carrier

def productObject (X Y : CoefficientHodgeCat.{u} R) : CoefficientHodgeCat.{u} R where
  carrier := ModuleCat.of R (X.carrier × Y.carrier)
  hodge := { realHodge := (RealHodgeCat.productObject (realObject R X) (realObject R Y)).hodge.transport (productRealEquiv R X Y).symm }

def productFst (X Y : CoefficientHodgeCat.{u} R) : productObject R X Y ⟶ X where
  linear := LinearMap.fst R X.carrier Y.carrier
  preserves := by
    let g := (RealHodgeCat.productFst (realObject R X) (realObject R Y)).comp
      (RealHodgeMorphism.transportInv (RealHodgeCat.productObject (realObject R X) (realObject R Y)).hodge
        (productRealEquiv R X Y).symm)
    have he : g.linear=(LinearMap.fst R X.carrier Y.carrier).baseChange ℝ := by
      dsimp [g,RealHodgeMorphism.comp,RealHodgeMorphism.transportInv,RealHodgeMorphism.equivInverse,RealHodgeCat.productFst,RealHodgeCat.productSnd,realObject,CoefficientRealification.Carrier]
      apply TensorProduct.AlgebraTensorModule.ext
      intro z v
      rfl
    simpa only [productObject,realObject,he] using g.preserves

def productSnd (X Y : CoefficientHodgeCat.{u} R) : productObject R X Y ⟶ Y where
  linear := LinearMap.snd R X.carrier Y.carrier
  preserves := by
    let g := (RealHodgeCat.productSnd (realObject R X) (realObject R Y)).comp
      (RealHodgeMorphism.transportInv (RealHodgeCat.productObject (realObject R X) (realObject R Y)).hodge
        (productRealEquiv R X Y).symm)
    have he : g.linear=(LinearMap.snd R X.carrier Y.carrier).baseChange ℝ := by
      dsimp [g,RealHodgeMorphism.comp,RealHodgeMorphism.transportInv,RealHodgeMorphism.equivInverse,RealHodgeCat.productFst,RealHodgeCat.productSnd,realObject,CoefficientRealification.Carrier]
      apply TensorProduct.AlgebraTensorModule.ext
      intro z v
      rfl
    simpa only [productObject,realObject,he] using g.preserves

def productLift {Z X Y : CoefficientHodgeCat.{u} R} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ productObject R X Y where
  linear := f.linear.prod g.linear
  preserves := by
    let h := (RealHodgeMorphism.transportMap
      (RealHodgeCat.productObject (realObject R X) (realObject R Y)).hodge (productRealEquiv R X Y).symm).comp
      (RealHodgeCat.productLift (Z:=realObject R Z) (X:=realObject R X) (Y:=realObject R Y) f.realify g.realify)
    have he : h.linear=(f.linear.prod g.linear).baseChange ℝ := by
      change (productRealEquiv R X Y).symm.toLinearMap.comp ((f.linear.baseChange ℝ).prod (g.linear.baseChange ℝ)) = _
      ext v
      apply (productRealEquiv R X Y).injective
      change (productRealEquiv R X Y) ((productRealEquiv R X Y).symm
        (1 ⊗ₜ[R] f.linear v,1 ⊗ₜ[R] g.linear v)) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    simpa only [productObject,realObject,he] using h.preserves

def productFan (X Y : CoefficientHodgeCat.{u} R) : BinaryFan X Y :=
  BinaryFan.mk (productFst R X Y) (productSnd R X Y)

def productFanIsLimit (X Y : CoefficientHodgeCat.{u} R) : IsLimit (productFan R X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g => productLift R f g)
    (fun _ _ => by apply CoefficientHodgeMorphism.linear_ext; rfl)
    (fun _ _ => by apply CoefficientHodgeMorphism.linear_ext; rfl)
    (fun {Z} f g m hfst hsnd => by
      apply CoefficientHodgeMorphism.linear_ext
      ext x
      exact Prod.ext (congrArg (fun t : Z ⟶ X => t.linear x) hfst)
        (congrArg (fun t : Z ⟶ Y => t.linear x) hsnd))
instance (X Y : CoefficientHodgeCat.{u} R) : HasBinaryProduct X Y :=
  ⟨⟨⟨productFan R X Y,productFanIsLimit R X Y⟩⟩⟩
instance : HasBinaryProducts (CoefficientHodgeCat.{u} R) := hasBinaryProducts_of_hasLimit_pair _
end CodexAIGC.MixedHodge.CoefficientHodgeCat