import CodexAIGCCoefficientPureTensorCoherenceSquares
import CodexAIGCCoefficientPureTensorFunctors
import CodexAIGCRealHodgeTensorUnit

/-! Coherent tensor maps on the original coefficient modules. Their Hodge
preservation is derived from canonical real scalar-extension squares. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
namespace CoefficientHodgeMorphism
variable {R V U T : Type*} [CommRing R] [Algebra R ℝ]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]

local instance : AddCommGroup (ℝ ⊗[R] V) := TensorProduct.addCommGroup
local instance : AddCommGroup (ℝ ⊗[R] U) := TensorProduct.addCommGroup
local instance : AddCommGroup (ℝ ⊗[R] T) := TensorProduct.addCommGroup

def equivInverse {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}
    (e : V ≃ₗ[R] U)
    (hp : ∀ i,(H.realHodge.component i).map
      ((e.toLinearMap.baseChange ℝ).baseChange ℂ) ≤ G.realHodge.component i) :
    CoefficientHodgeMorphism G H where
  linear := e.symm.toLinearMap
  preserves i := (RealHodgeMorphism.equivInverse (e.baseChange R ℝ) hp).preserves i

def tensorComm (H : CoefficientHodgeStructure R V) (G : CoefficientHodgeStructure R U) :
    CoefficientHodgeMorphism (H.tensor G) (G.tensor H) := by
  let e := CoefficientTensor.realEquiv (R:=R) (V:=V) (U:=U)
  let e' := CoefficientTensor.realEquiv (R:=R) (V:=U) (U:=V)
  let t := (RealHodgeMorphism.transportMap (G.realHodge.tensor H.realHodge) e'.symm).comp
    ((RealHodgeMorphism.tensorComm H.realHodge G.realHodge).comp
      (RealHodgeMorphism.transportInv (H.realHodge.tensor G.realHodge) e.symm))
  have he : t.linear = (TensorProduct.comm R V U).toLinearMap.baseChange ℝ := by
    apply LinearMap.ext
    intro x
    apply e'.injective
    dsimp [t,RealHodgeMorphism.comp,RealHodgeMorphism.transportMap,
      RealHodgeMorphism.transportInv,RealHodgeMorphism.equivInverse,
      RealHodgeMorphism.tensorComm,RealHodgeMorphism.ofTensor]
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun (CoefficientTensor.realEquiv_comm (R:=R) (V:=V) (U:=U)) x
  refine ⟨(TensorProduct.comm R V U).toLinearMap,?_⟩
  intro i
  have ht := t.preserves i
  rw [he] at ht
  exact ht

def assocLeftReal (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (J : CoefficientHodgeStructure R T) :
    RealHodgeMorphism ((H.tensor G).tensor J).realHodge
      ((H.realHodge.tensor G.realHodge).tensor J.realHodge) :=
  ((RealHodgeMorphism.transportInv (H.realHodge.tensor G.realHodge)
    (CoefficientTensor.realEquiv (R:=R) (V:=V) (U:=U)).symm).tensor
      (RealHodgeMorphism.id J.realHodge)).comp
    (RealHodgeMorphism.transportInv ((H.tensor G).realHodge.tensor J.realHodge)
      (CoefficientTensor.realEquiv (R:=R) (V:=V ⊗[R] U) (U:=T)).symm)

def assocRightRealInv (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (J : CoefficientHodgeStructure R T) :
    RealHodgeMorphism (H.realHodge.tensor (G.realHodge.tensor J.realHodge))
      (H.tensor (G.tensor J)).realHodge :=
  (RealHodgeMorphism.transportMap (H.realHodge.tensor (G.tensor J).realHodge)
    (CoefficientTensor.realEquiv (R:=R) (V:=V) (U:=U ⊗[R] T)).symm).comp
    ((RealHodgeMorphism.id H.realHodge).tensor
      (RealHodgeMorphism.transportMap (G.realHodge.tensor J.realHodge)
        (CoefficientTensor.realEquiv (R:=R) (V:=U) (U:=T)).symm))

theorem assocLeftReal_linear (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (J : CoefficientHodgeStructure R T) :
    (assocLeftReal H G J).linear =
      (CoefficientTensor.assocLeftRealEquiv (R:=R) (V:=V) (U:=U) (T:=T)).toLinearMap := rfl

theorem assocRightRealInv_linear (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (J : CoefficientHodgeStructure R T) :
    (assocRightRealInv H G J).linear =
      (CoefficientTensor.assocRightRealEquiv (R:=R) (V:=V) (U:=U) (T:=T)).symm.toLinearMap := rfl
def tensorAssoc (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (J : CoefficientHodgeStructure R T) :
    CoefficientHodgeMorphism ((H.tensor G).tensor J) (H.tensor (G.tensor J)) := by
  let t := (assocRightRealInv H G J).comp
    ((RealHodgeMorphism.tensorAssoc H.realHodge G.realHodge J.realHodge).comp
      (assocLeftReal H G J))
  have he : t.linear = (TensorProduct.assoc R V U T).toLinearMap.baseChange ℝ := by
    apply LinearMap.ext
    intro x
    apply (CoefficientTensor.assocRightRealEquiv (R:=R) (V:=V) (U:=U) (T:=T)).injective
    change CoefficientTensor.assocRightRealEquiv
      ((assocRightRealInv H G J).linear
        ((RealHodgeMorphism.tensorAssoc H.realHodge G.realHodge J.realHodge).linear
          ((assocLeftReal H G J).linear x))) = _
    rw [assocLeftReal_linear,assocRightRealInv_linear]
    simp only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun (CoefficientTensor.realEquiv_assoc (R:=R) (V:=V) (U:=U) (T:=T)) x
  refine ⟨(TensorProduct.assoc R V U T).toLinearMap,?_⟩
  intro i
  have ht := t.preserves i
  rw [he] at ht
  exact ht

def tensorAssocInv (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (J : CoefficientHodgeStructure R T) :
    CoefficientHodgeMorphism (H.tensor (G.tensor J)) ((H.tensor G).tensor J) :=
  equivInverse (TensorProduct.assoc R V U T) (tensorAssoc H G J).preserves
end CoefficientHodgeMorphism
end CodexAIGC.MixedHodge