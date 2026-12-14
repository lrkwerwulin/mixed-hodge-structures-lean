import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.AlternatingCoordinateExpansion
open Module
attribute [local instance] Classical.propDecidable
abbrev E (d : ℕ) := Fin d → ℂ
abbrev Index (d p : ℕ) := Set.powersetCard (Fin d) p

def enumerate {d p : ℕ} (s : Index d p) : Fin p ↪o Fin d :=
  Set.powersetCard.ofFinEmbEquiv.symm s

def basis (d p : ℕ) : Basis (Index d p) ℂ (⋀[ℂ]^p (E d)) :=
  (Pi.basisFun ℂ (Fin d)).exteriorPower p

def coefficient {d p : ℕ} (a : (E d) [⋀^Fin p]→ₗ[ℂ] ℂ) (s : Index d p) : ℂ :=
  a (fun i => Pi.single (enumerate s i) 1)

def determinant {d p : ℕ} (s : Index d p) (v : Fin p → E d) : ℂ :=
  Matrix.det (fun i j => v j (enumerate s i))

theorem repr_ιMulti {d p : ℕ} (s : Index d p) (v : Fin p → E d) :
    (basis d p).repr (exteriorPower.ιMulti ℂ p v) s = determinant s v := by
  dsimp only [basis]
  rw [exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [Basis.coord_apply,Pi.basisFun_repr]
  change Matrix.det (fun i j => v i (enumerate s j)) = determinant s v
  exact (Matrix.det_transpose (fun i j => v i (enumerate s j))).symm

theorem lift_basis {d p : ℕ} (a : (E d) [⋀^Fin p]→ₗ[ℂ] ℂ) (s : Index d p) :
    exteriorPower.alternatingMapLinearEquiv a (basis d p s) = coefficient a s := by
  simp only [basis,exteriorPower.basis_apply,exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  apply congrArg a
  funext i
  exact Pi.basisFun_apply ℂ (Fin d) (enumerate s i)

theorem expansion {d p : ℕ} (a : (E d) [⋀^Fin p]→ₗ[ℂ] ℂ) (v : Fin p → E d) :
    a v = ∑ s : Index d p, coefficient a s * determinant s v := by
  classical
  let A := exteriorPower.alternatingMapLinearEquiv a
  calc
    a v = A (exteriorPower.ιMulti ℂ p v) :=
      (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti a v).symm
    _ = A (∑ s : Index d p, (basis d p).repr (exteriorPower.ιMulti ℂ p v) s • basis d p s) :=
      congrArg A ((basis d p).sum_repr (exteriorPower.ιMulti ℂ p v)).symm
    _ = ∑ s : Index d p, coefficient a s * determinant s v := by
      simp only [map_sum,map_smul,smul_eq_mul,repr_ιMulti,A,lift_basis,mul_comm]

abbrev SortedIndex (d p : ℕ) := {f : Fin p → Fin d // StrictMono f}

instance sortedIndexFintype (d p : ℕ) : Fintype (SortedIndex d p) :=
  inferInstanceAs (Fintype {f : Fin p → Fin d // StrictMono f})

def embeddingEquiv (d p : ℕ) : SortedIndex d p ≃ (Fin p ↪o Fin d) where
  toFun f := OrderEmbedding.ofStrictMono f.val f.property
  invFun f := ⟨f,f.strictMono⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv f := by ext i; rfl

def sortedEquiv (d p : ℕ) : SortedIndex d p ≃ Index d p :=
  (embeddingEquiv d p).trans Set.powersetCard.ofFinEmbEquiv

theorem enumerate_sorted {d p : ℕ} (J : SortedIndex d p) (i : Fin p) :
    enumerate (sortedEquiv d p J) i = J.val i := by
  change (Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofFinEmbEquiv ((embeddingEquiv d p) J))) i = J.val i
  rw [Equiv.symm_apply_apply]
  rfl

theorem sorted_expansion {d p : ℕ} (a : (E d) [⋀^Fin p]→ₗ[ℂ] ℂ) (v : Fin p → E d) :
    a v = ∑ J : SortedIndex d p,
      a (fun i => Pi.single (J.val i) 1) * Matrix.det (fun i j => v j (J.val i)) := by
  classical
  calc
    a v = ∑ s : Index d p, coefficient a s * determinant s v := expansion a v
    _ = ∑ J : SortedIndex d p,
        a (fun i => Pi.single (J.val i) 1) * Matrix.det (fun i j => v j (J.val i)) := by
      rw [← (sortedEquiv d p).sum_comp]
      apply Finset.sum_congr rfl
      intro J hJ
      simp only [coefficient,determinant,enumerate_sorted]

end CodexAIGC.AlternatingCoordinateExpansion
