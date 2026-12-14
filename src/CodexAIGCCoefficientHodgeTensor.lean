import CodexAIGCCoefficientHodgeStructure
import CodexAIGCRealHodgeHom
import CodexAIGCRealHodgeTensor
import CodexAIGCPureTensorHodgeNumbers
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTensor
variable {R V U : Type*} [CommRing R] [Algebra R ℝ]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

/-- Canonical real scalar extension of the actual original tensor module. -/
def realEquiv : ℝ ⊗[R] (V ⊗[R] U) ≃ₗ[ℝ]
    (ℝ ⊗[R] V) ⊗[ℝ] (ℝ ⊗[R] U) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange R ℝ V U

@[simp] theorem realEquiv_tmul (a : ℝ) (v : V) (u : U) :
    realEquiv (a ⊗ₜ[R] (v ⊗ₜ[R] u)) =
      (a ⊗ₜ[R] v) ⊗ₜ[ℝ] (1 ⊗ₜ[R] u) := by
  simp [realEquiv]
end CoefficientTensor
namespace CoefficientHodgeStructure
variable {R V U : Type*} [CommRing R] [Algebra R ℝ]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

/-- The carrier is the genuine R-tensor product, including all its torsion.
Only its realification is used to derive the Hodge decomposition. -/
def tensor (H : CoefficientHodgeStructure R V) (G : CoefficientHodgeStructure R U) :
    CoefficientHodgeStructure R (V ⊗[R] U) where
  realHodge := (H.realHodge.tensor G.realHodge).transport CoefficientTensor.realEquiv.symm
end CoefficientHodgeStructure
namespace RealHodgeStructure
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

theorem tensor_isWeight (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    {k l : ℤ} (hk : H.IsWeight k) (hl : G.IsWeight l) : (H.tensor G).IsWeight (k+l) := by
  intro d hd
  apply le_antisymm ?_ bot_le
  change (⨆ i : TensorIndex, ⨆ (_ : tensorDegree i=d), H.tensorPairComponent G i) ≤ ⊥
  refine iSup_le fun i => iSup_le fun hi => ?_
  have hfst := congrArg Prod.fst hi
  have hsnd := congrArg Prod.snd hi
  change i.1.1+i.2.1=d.1 at hfst
  change i.1.2+i.2.2=d.2 at hsnd
  by_cases h : i.1.1+i.1.2=k
  · have h' : i.2.1+i.2.2≠l := by omega
    simp [tensorPairComponent, hl i.2 h', tensorSubspace_bot_right]
  · simp [tensorPairComponent, hk i.1 h, tensorSubspace_bot_left]
end RealHodgeStructure
namespace CoefficientHodgeStructure
variable {R V U : Type*} [CommRing R] [Algebra R ℝ]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

theorem tensor_isWeight (H : CoefficientHodgeStructure R V) (G : CoefficientHodgeStructure R U)
    {k l : ℤ} (hk : H.IsWeight k) (hl : G.IsWeight l) : (H.tensor G).IsWeight (k+l) := by
  intro i hi
  change ((H.realHodge.tensor G.realHodge).component i).map
    (CoefficientTensor.realEquiv.symm.toLinearMap.baseChange ℂ) = ⊥
  rw [RealHodgeStructure.tensor_isWeight H.realHodge G.realHodge hk hl i hi,Submodule.map_bot]
end CoefficientHodgeStructure
end CodexAIGC.MixedHodge