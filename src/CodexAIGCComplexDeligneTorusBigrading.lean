import CodexAIGCSplitTorusCoactionFromDecomposition
import Mathlib.Analysis.Complex.Basic

/-! Definition 2.6 in the algebraic representation sense: the complex
Deligne torus has coordinate Hopf algebra C[Z x Z]. Its genuine coactions
are equivalent to internal bigradings, with the source inverse-character
convention (a,b) acting on type (p,q) by a^(-p)b^(-q).
Real descent and its conjugation condition are separate targets. -/
noncomputable section
open scoped TensorProduct DirectSum
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
abbrev CoordinateAlgebra := SplitTorus.CoordinateAlgebra ℂ (ℤ × ℤ)

def indexEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun i := (-i.1,-i.2)
  invFun i := (-i.1,-i.2)
  left_inv i := by ext <;> simp
  right_inv i := by ext <;> simp

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
abbrev Representation := SplitTorus.Comodule ℂ (ℤ × ℤ) V

structure Bigrading where
  component : ℤ × ℤ → Submodule ℂ V
  internal : DirectSum.IsInternal component

theorem reindex_internal (A : ℤ × ℤ → Submodule ℂ V)
    (hA : DirectSum.IsInternal A) :
    DirectSum.IsInternal (fun i => A (indexEquiv i)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact hA.submodule_iSupIndep.comp indexEquiv.injective
  · have he : (⨆ i, A (indexEquiv i)) = ⨆ i, A i := by
      apply le_antisymm
      · exact iSup_le (fun i => le_iSup A (indexEquiv i))
      · apply iSup_le
        intro i
        simpa only [Equiv.apply_symm_apply] using
          le_iSup (fun j => A (indexEquiv j)) (indexEquiv.symm i)
    exact he.trans hA.submodule_iSup_eq_top

namespace Representation
def component (D : Representation (V := V)) (i : ℤ × ℤ) : Submodule ℂ V :=
  D.weightSpace (indexEquiv i)

def toBigrading (D : Representation (V := V)) : Bigrading (V := V) :=
  ⟨D.component, reindex_internal D.weightSpace D.weightSpaces_internal⟩

@[simp] theorem component_coaction (D : Representation (V := V)) (p q : ℤ) (x : V) :
    x ∈ D.component (p,q) ↔
      D.coaction x = SplitTorus.character ℂ (ℤ × ℤ) (-p,-q) ⊗ₜ[ℂ] x :=
  D.mem_weightSpace _ x
end Representation

namespace Bigrading
def toRepresentation (A : Bigrading (V := V)) : Representation (V := V) :=
  SplitTorus.ofInternal (fun i => A.component (indexEquiv i))
    (reindex_internal A.component A.internal)

theorem toRepresentation_component (A : Bigrading (V := V)) (i : ℤ × ℤ) :
    A.toRepresentation.component i = A.component i := by
  rw [Representation.component, toRepresentation, SplitTorus.ofInternal_weightSpace]
  have he : indexEquiv (indexEquiv i) = i := by ext <;> simp [indexEquiv]
  rw [he]
end Bigrading

end CodexAIGC.MixedHodge.ComplexDeligneTorus
