import CodexAIGCSl2AmbientPrimitiveCoefficients
import Mathlib.Algebra.Lie.DirectSum

/-! The actual Casimir decomposition and its projections are Lie morphisms. -/
noncomputable section
open DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

local instance (m : ℕ) : LieRingModule RealSl2
    (positivePrimitiveBlock (V := V) m).toSubmodule :=
  (positivePrimitiveBlock (V := V) m).instLieRingModuleSubtypeMem

local instance (m : ℕ) : LieModule ℝ RealSl2
    (positivePrimitiveBlock (V := V) m).toSubmodule :=
  (positivePrimitiveBlock (V := V) m).instLieModule

def positivePrimitiveBlocksLieEquiv :
    (⨁ (m : ℕ),positivePrimitiveBlock (V := V) m) ≃ₗ⁅ℝ,RealSl2⁆ V :=
  { LinearEquiv.ofBijective
      (DirectSum.coeLinearMap (fun m => (positivePrimitiveBlock (V := V) m).toSubmodule))
      (book_positive_primitive_blocks (V := V)).choose_spec.2 with
    map_lie' := by
      intro X x
      change DirectSum.coeLinearMap (fun m => (positivePrimitiveBlock (V := V) m).toSubmodule)
        ⁅X,(x : ⨁ (m : ℕ),positivePrimitiveBlock (V := V) m)⁆=
        ⁅X,DirectSum.coeLinearMap (fun m => (positivePrimitiveBlock (V := V) m).toSubmodule) x⁆
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simp only [lie_add,map_add,hx,hy]
      | of i x =>
        have h := (DirectSum.lieModuleOf ℝ ℕ RealSl2
          (fun m => positivePrimitiveBlock (V := V) m) i).map_lie X x
        change DirectSum.of (fun m => positivePrimitiveBlock (V := V) m) i ⁅X,x⁆=
          ⁅X,DirectSum.of (fun m => positivePrimitiveBlock (V := V) m) i x⁆ at h
        rw [← h]
        change DirectSum.coeLinearMap (fun m => (positivePrimitiveBlock (V := V) m).toSubmodule)
          (DirectSum.of (fun m => (positivePrimitiveBlock (V := V) m).toSubmodule) i ⁅X,x⁆)=
          ⁅X,DirectSum.coeLinearMap (fun m => (positivePrimitiveBlock (V := V) m).toSubmodule)
            (DirectSum.of (fun m => (positivePrimitiveBlock (V := V) m).toSubmodule) i x)⁆
        rw [DirectSum.coeLinearMap_of,DirectSum.coeLinearMap_of]
        rfl }

def positivePrimitiveBlockProjection (m : ℕ) : V →ₗ⁅ℝ,RealSl2⁆ positivePrimitiveBlock (V := V) m :=
  (DirectSum.lieModuleComponent ℝ ℕ RealSl2 (fun r => positivePrimitiveBlock (V := V) r) m).comp
    (positivePrimitiveBlocksLieEquiv (V := V)).symm.toLieModuleHom

end CodexAIGC.MixedHodge.Sl2Lefschetz
