import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Pi

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.IntersectionDeterminant

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- The ordered exterior basis of the finite coordinate module. -/
def coordinateIso (q : ℕ) :
    (⋀[ℚ]^q (ι → ℚ)) ≃ₗ[ℚ] (Set.powersetCard ι q → ℚ) :=
  ((Pi.basisFun ℚ ι).exteriorPower q).equivFun

theorem coordinateIso_pure (q : ℕ) (v : Fin q → ι → ℚ) (I : Set.powersetCard ι q) :
    coordinateIso q (exteriorPower.ιMulti ℚ q v) I =
      (Matrix.of fun i j => v i (Set.powersetCard.ofFinEmbEquiv.symm I j)).det := by
  let B := Pi.basisFun ℚ ι
  change (B.exteriorPower q).repr (exteriorPower.ιMulti ℚ q v) I = _
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1

#print axioms coordinateIso_pure

end CodexAIGC.IntersectionDeterminant

