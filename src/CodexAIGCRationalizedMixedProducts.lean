import CodexAIGCRationalizedMixedUniversal
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
noncomputable section
open scoped TensorProduct
universe u v
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RationalizedMixedHodgeCat
open CategoryTheory CategoryTheory.Limits
variable (R : Subring ℝ) [IsNoetherianRing R]
  (K : Type v) [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] (e : K ≃ₐ[R] R ⊗[ℤ] ℚ)
def fieldObject (X : RationalizedMixedHodgeCat.{u} R K e) : FieldMixedHodgeCat.{max u v} K where
  carrier := ModuleCat.of K (K ⊗[R] X.carrier)
  hodge := X.hodge.fieldHodge
abbrev productFieldEquiv (X Y : RationalizedMixedHodgeCat.{u} R K e) :
    K ⊗[R] (X.carrier × Y.carrier) ≃ₗ[K] (K ⊗[R] X.carrier) × (K ⊗[R] Y.carrier) :=
  TensorProduct.prodRight R K K X.carrier Y.carrier
def productObject (X Y : RationalizedMixedHodgeCat.{u} R K e) : RationalizedMixedHodgeCat.{u} R K e where
  carrier := ModuleCat.of R (X.carrier × Y.carrier)
  hodge := {
    fieldHodge :=
      (FieldMixedHodgeCat.productObject (fieldObject R K e X) (fieldObject R K e Y)).hodge.transport
        (productFieldEquiv R K e X Y) }
def productFst (X Y : RationalizedMixedHodgeCat.{u} R K e) : productObject R K e X Y ⟶ X := by
  let g := (FieldMixedHodgeCat.productFst (fieldObject R K e X) (fieldObject R K e Y)).comp
    (FieldMixedHodgeStructure.transportMap
      (FieldMixedHodgeCat.productObject (fieldObject R K e X) (fieldObject R K e Y)).hodge
      (productFieldEquiv R K e X Y))
  have he : g.linear=(LinearMap.fst R X.carrier Y.carrier).baseChange K := by
    dsimp [g,FieldMixedHodgeMorphism.comp,FieldMixedHodgeStructure.transportMap,
      FieldMixedHodgeCat.productFst,fieldObject,productFieldEquiv]
    apply TensorProduct.AlgebraTensorModule.ext
    intro z v
    rfl
  exact RationalizedCoefficientMixedHodgeMorphism.ofFieldMap _ g he
def productSnd (X Y : RationalizedMixedHodgeCat.{u} R K e) : productObject R K e X Y ⟶ Y := by
  let g := (FieldMixedHodgeCat.productSnd (fieldObject R K e X) (fieldObject R K e Y)).comp
    (FieldMixedHodgeStructure.transportMap
      (FieldMixedHodgeCat.productObject (fieldObject R K e X) (fieldObject R K e Y)).hodge
      (productFieldEquiv R K e X Y))
  have he : g.linear=(LinearMap.snd R X.carrier Y.carrier).baseChange K := by
    dsimp [g,FieldMixedHodgeMorphism.comp,FieldMixedHodgeStructure.transportMap,
      FieldMixedHodgeCat.productSnd,fieldObject,productFieldEquiv]
    apply TensorProduct.AlgebraTensorModule.ext
    intro z v
    rfl
  exact RationalizedCoefficientMixedHodgeMorphism.ofFieldMap _ g he
def productLift {Z X Y : RationalizedMixedHodgeCat.{u} R K e} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ productObject R K e X Y := by
  let h := (FieldMixedHodgeStructure.transportInv
    (FieldMixedHodgeCat.productObject (fieldObject R K e X) (fieldObject R K e Y)).hodge
      (productFieldEquiv R K e X Y)).comp
    (FieldMixedHodgeCat.productLift (Z:=fieldObject R K e Z) f.fieldMorphism g.fieldMorphism)
  have he : h.linear=(f.linear.prod g.linear).baseChange K := by
    change (productFieldEquiv R K e X Y).symm.toLinearMap.comp
      ((f.linear.baseChange K).prod (g.linear.baseChange K)) = _
    apply TensorProduct.AlgebraTensorModule.ext
    intro z v
    apply (productFieldEquiv R K e X Y).injective
    change (productFieldEquiv R K e X Y) ((productFieldEquiv R K e X Y).symm
      (z ⊗ₜ[R] f.linear v,z ⊗ₜ[R] g.linear v)) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  exact RationalizedCoefficientMixedHodgeMorphism.ofFieldMap _ h he
def productFan (X Y : RationalizedMixedHodgeCat.{u} R K e) : BinaryFan X Y :=
  BinaryFan.mk (productFst R K e X Y) (productSnd R K e X Y)
def productFanIsLimit (X Y : RationalizedMixedHodgeCat.{u} R K e) : IsLimit (productFan R K e X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g => productLift R K e f g)
    (fun _ _ => by apply RationalizedCoefficientMixedHodgeMorphism.linear_ext; rfl)
    (fun _ _ => by apply RationalizedCoefficientMixedHodgeMorphism.linear_ext; rfl)
    (fun {Z} f g m hfst hsnd => by
      apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
      ext x
      exact Prod.ext (congrArg (fun t : Z ⟶ X => t.linear x) hfst)
        (congrArg (fun t : Z ⟶ Y => t.linear x) hsnd))
instance (X Y : RationalizedMixedHodgeCat.{u} R K e) : HasBinaryProduct X Y :=
  ⟨⟨⟨productFan R K e X Y,productFanIsLimit R K e X Y⟩⟩⟩
instance : HasBinaryProducts (RationalizedMixedHodgeCat.{u} R K e) := hasBinaryProducts_of_hasLimit_pair _
end CodexAIGC.MixedHodge.RationalizedMixedHodgeCat