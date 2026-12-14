import CodexAIGCComplexDeligneTorusBigrading

/-! The actual split complex Deligne-torus coaction and its internal
bigrading determine each other. Reconstruction uses the counital,
coassociative weight decomposition, rather than an extra decomposition
assumption on the representation. Real descent is a separate construction. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℂ V]

namespace Bigrading
@[ext] theorem ext {A B : Bigrading (V := V)}
    (h : ∀ i, A.component i = B.component i) : A = B := by
  cases A with
  | mk a ha =>
    cases B with
    | mk b hb =>
      have he : a = b := funext h
      subst b
      rfl

theorem toRepresentation_toBigrading (A : Bigrading (V := V)) :
    A.toRepresentation.toBigrading = A := by
  apply ext
  intro i
  exact toRepresentation_component A i
end Bigrading

namespace Representation
@[ext] theorem ext {D E : Representation (V := V)}
    (h : D.coaction = E.coaction) : D = E := by
  cases D
  cases E
  cases h
  rfl

theorem toBigrading_toRepresentation (D : Representation (V := V)) :
    D.toBigrading.toRepresentation = D := by
  apply ext
  have hc (A B : (ℤ × ℤ) → Submodule ℂ V) (hA : DirectSum.IsInternal A)
      (hB : DirectSum.IsInternal B) (he : A = B) :
      (SplitTorus.ofInternal A hA).coaction = (SplitTorus.ofInternal B hB).coaction := by
    subst B
    rfl
  have hi : (fun i => D.toBigrading.component (indexEquiv i)) = D.weightSpace := by
    funext i
    change D.weightSpace (indexEquiv (indexEquiv i)) = D.weightSpace i
    have he : indexEquiv (indexEquiv i) = i := by
      ext <;> simp [indexEquiv]
    rw [he]
  exact (hc _ _ _ D.weightSpaces_internal hi).trans
    (SplitTorus.ofInternal_weightSpaces_coaction D)
end Representation

/-- Algebraic complex Deligne-torus representations are actual internal
bigradings, with the inverse-character convention of Definition 2.6. -/
def representationBigradingEquiv : Representation (V := V) ≃ Bigrading (V := V) where
  toFun := Representation.toBigrading
  invFun := Bigrading.toRepresentation
  left_inv := Representation.toBigrading_toRepresentation
  right_inv := Bigrading.toRepresentation_toBigrading

@[simp] theorem representationBigradingEquiv_apply (D : Representation (V := V)) :
    representationBigradingEquiv D = D.toBigrading := rfl

@[simp] theorem representationBigradingEquiv_symm_apply (A : Bigrading (V := V)) :
    representationBigradingEquiv.symm A = A.toRepresentation := rfl
end CodexAIGC.MixedHodge.ComplexDeligneTorus