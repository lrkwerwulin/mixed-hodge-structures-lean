import CodexAIGCCoefficientPureTensorUnit

/-! Canonical actual-coefficient tensor isomorphisms in the full finite
Hodge category, including multiweights and retained torsion. The scalar
coefficient universe matches the object universe for the bundled unit. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.CoefficientHodgeCat
open CategoryTheory
open scoped TensorProduct
variable {R : Type u} [CommRing R] [Algebra R ℝ]

def tensorBraiding (X Y : CoefficientHodgeCat.{u} R) :
    tensorObject X Y ≅ tensorObject Y X where
  hom := CoefficientHodgeMorphism.tensorComm X.hodge Y.hodge
  inv := CoefficientHodgeMorphism.tensorComm Y.hodge X.hodge
  hom_inv_id := by
    apply CoefficientHodgeMorphism.linear_ext
    change (TensorProduct.comm R Y.carrier X.carrier).toLinearMap.comp (TensorProduct.comm R X.carrier Y.carrier).toLinearMap = LinearMap.id
    ext x y
    rfl
  inv_hom_id := by
    apply CoefficientHodgeMorphism.linear_ext
    change (TensorProduct.comm R X.carrier Y.carrier).toLinearMap.comp (TensorProduct.comm R Y.carrier X.carrier).toLinearMap = LinearMap.id
    ext x y
    rfl

def tensorAssociator (X Y Z : CoefficientHodgeCat.{u} R) :
    tensorObject (tensorObject X Y) Z ≅ tensorObject X (tensorObject Y Z) where
  hom := CoefficientHodgeMorphism.tensorAssoc X.hodge Y.hodge Z.hodge
  inv := CoefficientHodgeMorphism.tensorAssocInv X.hodge Y.hodge Z.hodge
  hom_inv_id := by
    apply CoefficientHodgeMorphism.linear_ext
    change (TensorProduct.assoc R X.carrier Y.carrier Z.carrier).symm.toLinearMap.comp (TensorProduct.assoc R X.carrier Y.carrier Z.carrier).toLinearMap = LinearMap.id
    ext x
    simp
  inv_hom_id := by
    apply CoefficientHodgeMorphism.linear_ext
    change (TensorProduct.assoc R X.carrier Y.carrier Z.carrier).toLinearMap.comp (TensorProduct.assoc R X.carrier Y.carrier Z.carrier).symm.toLinearMap = LinearMap.id
    ext x
    simp

def tensorUnitObject : CoefficientHodgeCat.{u} R where
  carrier := ModuleCat.of R (ULift.{u} R)
  hodge := CoefficientTensor.scalarUnit R

def tensorLeftUnitor (X : CoefficientHodgeCat.{u} R) :
    tensorObject tensorUnitObject X ≅ X where
  hom := CoefficientHodgeMorphism.tensorLid X.hodge
  inv := CoefficientHodgeMorphism.tensorLidInv X.hodge
  hom_inv_id := by
    apply CoefficientHodgeMorphism.linear_ext
    change (CoefficientTensor.unitLidEquiv (R:=R) (V:=X.carrier)).symm.toLinearMap.comp
      (CoefficientTensor.unitLidEquiv (R:=R) (V:=X.carrier)).toLinearMap = LinearMap.id
    ext x
    simp
  inv_hom_id := by
    apply CoefficientHodgeMorphism.linear_ext
    change (CoefficientTensor.unitLidEquiv (R:=R) (V:=X.carrier)).toLinearMap.comp
      (CoefficientTensor.unitLidEquiv (R:=R) (V:=X.carrier)).symm.toLinearMap = LinearMap.id
    ext x
    simp

def tensorRightUnitor (X : CoefficientHodgeCat.{u} R) :
    tensorObject X tensorUnitObject ≅ X where
  hom := CoefficientHodgeMorphism.tensorRid X.hodge
  inv := CoefficientHodgeMorphism.tensorRidInv X.hodge
  hom_inv_id := by
    apply CoefficientHodgeMorphism.linear_ext
    change (CoefficientTensor.unitRidEquiv (R:=R) (V:=X.carrier)).symm.toLinearMap.comp
      (CoefficientTensor.unitRidEquiv (R:=R) (V:=X.carrier)).toLinearMap = LinearMap.id
    ext x
    simp
  inv_hom_id := by
    apply CoefficientHodgeMorphism.linear_ext
    change (CoefficientTensor.unitRidEquiv (R:=R) (V:=X.carrier)).toLinearMap.comp
      (CoefficientTensor.unitRidEquiv (R:=R) (V:=X.carrier)).symm.toLinearMap = LinearMap.id
    ext x
    simp

@[simp] theorem tensorBraiding_hom_linear (X Y : CoefficientHodgeCat.{u} R) :
    (tensorBraiding X Y).hom.linear = (TensorProduct.comm R X.carrier Y.carrier).toLinearMap := rfl

@[simp] theorem tensorAssociator_hom_linear (X Y Z : CoefficientHodgeCat.{u} R) :
    (tensorAssociator X Y Z).hom.linear =
      (TensorProduct.assoc R X.carrier Y.carrier Z.carrier).toLinearMap := rfl

@[simp] theorem tensorLeftUnitor_hom_tmul (X : CoefficientHodgeCat.{u} R)
    (q : ULift.{u} R) (x : X.carrier) :
    (tensorLeftUnitor X).hom.linear (q ⊗ₜ[R] x) = q.down • x := rfl

@[simp] theorem tensorRightUnitor_hom_tmul (X : CoefficientHodgeCat.{u} R)
    (x : X.carrier) (q : ULift.{u} R) :
    (tensorRightUnitor X).hom.linear (x ⊗ₜ[R] q) = q.down • x := rfl
theorem tensorBraiding_naturality {X Y X' Y' : CoefficientHodgeCat.{u} R}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorBraiding X' Y').hom.comp (f.tensor g) =
      (g.tensor f).comp (tensorBraiding X Y).hom := by
  apply CoefficientHodgeMorphism.linear_ext
  ext x y
  rfl

theorem tensorAssociator_naturality {X Y Z X' Y' Z' : CoefficientHodgeCat.{u} R}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (tensorAssociator X' Y' Z').hom.comp ((f.tensor g).tensor h) =
      (f.tensor (g.tensor h)).comp (tensorAssociator X Y Z).hom := by
  apply CoefficientHodgeMorphism.linear_ext
  ext x y z
  rfl

theorem tensorLeftUnitor_naturality {X Y : CoefficientHodgeCat.{u} R} (f : X ⟶ Y) :
    (tensorLeftUnitor Y).hom.comp ((CoefficientHodgeMorphism.id tensorUnitObject.hodge).tensor f) =
      f.comp (tensorLeftUnitor X).hom := by
  apply CoefficientHodgeMorphism.linear_ext
  ext q x
  exact (map_smul f.linear q.down x).symm

theorem tensorRightUnitor_naturality {X Y : CoefficientHodgeCat.{u} R} (f : X ⟶ Y) :
    (tensorRightUnitor Y).hom.comp (f.tensor (CoefficientHodgeMorphism.id tensorUnitObject.hodge)) =
      f.comp (tensorRightUnitor X).hom := by
  apply CoefficientHodgeMorphism.linear_ext
  ext x q
  exact (map_smul f.linear q.down x).symm
theorem tensorUnitObject_hodgePolynomial :
    (tensorUnitObject (R:=R)).hodge.hodgePolynomial = 1 :=
  CoefficientTensor.scalarUnit_hodgePolynomial R
end CodexAIGC.MixedHodge.CoefficientHodgeCat