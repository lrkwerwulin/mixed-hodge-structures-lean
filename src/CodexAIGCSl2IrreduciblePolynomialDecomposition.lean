import CodexAIGCSl2CompleteReducibility
import Mathlib.Algebra.Lie.DirectSum

/-! Every actual finite-dimensional real sl2 module is a finite algebraic
direct sum of the genuine homogeneous-polynomial modules from the book. -/
noncomputable section
open DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]

local instance (A : ι → LieSubmodule ℝ RealSl2 V) (i : ι) :
    LieRingModule RealSl2 (A i).toSubmodule := (A i).instLieRingModuleSubtypeMem
local instance (A : ι → LieSubmodule ℝ RealSl2 V) (i : ι) :
    LieModule ℝ RealSl2 (A i).toSubmodule := (A i).instLieModule

def internalLieDecompositionEquiv (A : ι → LieSubmodule ℝ RealSl2 V)
    (hA : DirectSum.IsInternal (fun i => (A i).toSubmodule)) :
    (⨁ i,A i) ≃ₗ⁅ℝ,RealSl2⁆ V :=
  { LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i => (A i).toSubmodule)) hA with
    map_lie' := by
      intro X x
      change DirectSum.coeLinearMap (fun i => (A i).toSubmodule)
        ⁅X,(x : ⨁ i,A i)⁆=⁅X,DirectSum.coeLinearMap (fun i => (A i).toSubmodule) x⁆
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simp only [lie_add,map_add,hx,hy]
      | of i x =>
        have h := (DirectSum.lieModuleOf ℝ ι RealSl2 (fun i => A i) i).map_lie X x
        change DirectSum.of (fun i => A i) i ⁅X,x⁆=⁅X,DirectSum.of (fun i => A i) i x⁆ at h
        rw [← h]
        change DirectSum.coeLinearMap (fun i => (A i).toSubmodule)
          (DirectSum.of (fun i => (A i).toSubmodule) i ⁅X,x⁆)=
          ⁅X,DirectSum.coeLinearMap (fun i => (A i).toSubmodule)
            (DirectSum.of (fun i => (A i).toSubmodule) i x)⁆
        rw [DirectSum.coeLinearMap_of,DirectSum.coeLinearMap_of]
        rfl }

def directSumLieEquiv {M N : ι → Type*}
    [∀ i,AddCommGroup (M i)] [∀ i,Module ℝ (M i)]
    [∀ i,LieRingModule RealSl2 (M i)] [∀ i,LieModule ℝ RealSl2 (M i)]
    [∀ i,AddCommGroup (N i)] [∀ i,Module ℝ (N i)]
    [∀ i,LieRingModule RealSl2 (N i)] [∀ i,LieModule ℝ RealSl2 (N i)]
    (e : ∀ i,M i ≃ₗ⁅ℝ,RealSl2⁆ N i) : (⨁ i,M i) ≃ₗ⁅ℝ,RealSl2⁆ (⨁ i,N i) :=
  { DirectSum.congrLinearEquiv (fun i => (e i).toLinearEquiv) with
    map_lie' := by
      intro X x
      apply DFinsupp.ext
      intro i
      change e i ⁅X,x i⁆=⁅X,e i (x i)⁆
      exact (e i).map_lie X (x i) }

variable [FiniteDimensional ℝ V]

instance primitiveChain_nontrivial (i : primitiveChainIndex (V := V)) :
    Nontrivial (primitiveChain (V := V) i) := by
  let basis := (primitiveBasisWitness (V := V) i.1 i.2).bookStringBasis i.1 rfl
  exact ⟨⟨basis 0,0,basis.ne_zero 0⟩⟩

def bookFinitePolynomialDecompositionEquiv :
    V ≃ₗ⁅ℝ,RealSl2⁆ (⨁ (i : primitiveChainIndex (V := V)),PolynomialModel.Homogeneous i.1) :=
  (internalLieDecompositionEquiv (primitiveChain (V := V)) (primitiveChains_internal (V := V))).symm.trans
    (directSumLieEquiv (primitiveChainPolynomialEquiv (V := V)))

end CodexAIGC.MixedHodge.Sl2Lefschetz
