import CodexAIGCSl2BookBasis
import Mathlib.Algebra.Lie.TensorProduct

/-! An explicit multiplicity-space type carrying the zero Lie action.
The wrapper's instances apply only to this type and preserve the original
representation's action on its underlying vector space. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def TrivialMultiplicity (P : Type*) := P

namespace TrivialMultiplicity
variable (P : Type*) [AddCommGroup P] [Module ℝ P]

instance : AddCommGroup (TrivialMultiplicity P) := inferInstanceAs (AddCommGroup P)
instance : Module ℝ (TrivialMultiplicity P) := inferInstanceAs (Module ℝ P)

def zeroRepresentation : RealSl2 →ₗ⁅ℝ⁆ Module.End ℝ (TrivialMultiplicity P) := 0

instance : LieRingModule RealSl2 (TrivialMultiplicity P) :=
  LieRingModule.compLieHom (TrivialMultiplicity P) (zeroRepresentation P)

instance : LieModule ℝ RealSl2 (TrivialMultiplicity P) :=
  LieModule.compLieHom (TrivialMultiplicity P) (zeroRepresentation P)

@[simp] theorem lie_zero (x : RealSl2) (v : TrivialMultiplicity P) : ⁅x,v⁆ = 0 := rfl

instance : LieModule.IsTrivial RealSl2 (TrivialMultiplicity P) where
  trivial := lie_zero P

def linearEquiv : TrivialMultiplicity P ≃ₗ[ℝ] P := LinearEquiv.refl ℝ P

end TrivialMultiplicity
end CodexAIGC.MixedHodge.Sl2Lefschetz
