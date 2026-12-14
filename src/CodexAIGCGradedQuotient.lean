import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! Linear functoriality of the quotient of one subspace by a smaller subspace. -/
noncomputable section
namespace CodexAIGC.MixedHodge

variable {K V W U : Type*} [Field K]
  [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

/-- `Q` considered as a subspace of `P`. With `Q ≤ P`, this is precisely `Q`. -/
abbrev relativeSubspace (P Q : Submodule K V) : Submodule K P :=
  Q.comap P.subtype

/-- The carrier of a graded piece: quotient of the subspace `P` itself. -/
abbrev GradedQuotient (P Q : Submodule K V) :=
  P ⧸ relativeSubspace P Q

/-- Canonical class of a vector in the numerator subspace. -/
def gradedClass (P Q : Submodule K V) : P →ₗ[K] GradedQuotient P Q :=
  (relativeSubspace P Q).mkQ

/-- Restrict an ambient linear map that preserves the numerator subspaces. -/
def numeratorMap (P : Submodule K V) (P' : Submodule K W)
    (f : V →ₗ[K] W) (hP : ∀ x, x ∈ P → f x ∈ P') : P →ₗ[K] P' where
  toFun x := ⟨f x, hP x x.property⟩
  map_add' x y := Subtype.ext (f.map_add x y)
  map_smul' a x := Subtype.ext (f.map_smul a x)

/-- The induced map on the actual quotients `P/Q`, for a map preserving both subspaces. -/
def gradedMap (P Q : Submodule K V) (P' Q' : Submodule K W)
    (f : V →ₗ[K] W)
    (hP : ∀ x, x ∈ P → f x ∈ P')
    (hQ : ∀ x, x ∈ Q → f x ∈ Q') :
    GradedQuotient P Q →ₗ[K] GradedQuotient P' Q' :=
  (relativeSubspace P Q).mapQ (relativeSubspace P' Q')
    (numeratorMap P P' f hP) (by
      intro x hx
      exact hQ x hx)

@[simp] theorem gradedMap_class (P Q : Submodule K V) (P' Q' : Submodule K W)
    (f : V →ₗ[K] W) (hP : ∀ x, x ∈ P → f x ∈ P')
    (hQ : ∀ x, x ∈ Q → f x ∈ Q') (x : P) :
    gradedMap P Q P' Q' f hP hQ (gradedClass P Q x) =
      gradedClass P' Q' (numeratorMap P P' f hP x) := rfl

/-- The naturality square with the two quotient projections commutes. -/
theorem gradedMap_naturality (P Q : Submodule K V) (P' Q' : Submodule K W)
    (f : V →ₗ[K] W) (hP : ∀ x, x ∈ P → f x ∈ P')
    (hQ : ∀ x, x ∈ Q → f x ∈ Q') :
    (gradedMap P Q P' Q' f hP hQ).comp (gradedClass P Q) =
      (gradedClass P' Q').comp (numeratorMap P P' f hP) := by
  ext x
  rfl

@[simp] theorem gradedMap_id (P Q : Submodule K V) :
    gradedMap P Q P Q LinearMap.id (fun _ hx => hx) (fun _ hx => hx) =
      LinearMap.id := by
  ext x
  rfl

/-- Functoriality under composition, with the actual subspace quotient as carrier. -/
theorem gradedMap_comp (P Q : Submodule K V) (P' Q' : Submodule K W)
    (P'' Q'' : Submodule K U) (f : V →ₗ[K] W) (g : W →ₗ[K] U)
    (hfP : ∀ x, x ∈ P → f x ∈ P') (hfQ : ∀ x, x ∈ Q → f x ∈ Q')
    (hgP : ∀ x, x ∈ P' → g x ∈ P'') (hgQ : ∀ x, x ∈ Q' → g x ∈ Q'') :
    gradedMap P Q P'' Q'' (g.comp f)
        (fun x hx => hgP (f x) (hfP x hx))
        (fun x hx => hgQ (f x) (hfQ x hx)) =
      (gradedMap P' Q' P'' Q'' g hgP hgQ).comp
        (gradedMap P Q P' Q' f hfP hfQ) := by
  ext x
  rfl

end CodexAIGC.MixedHodge


namespace CodexAIGC.MixedHodge
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The complex-linear image of `ℂ ⊗ Q` in `ℂ ⊗ P`, using the relative subspace. -/
abbrev complexExtendedDenominator (P Q : Submodule ℚ V) :
    Submodule ℂ (ℂ ⊗[ℚ] P) :=
  LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ
    ((relativeSubspace P Q).subtype.restrictScalars ℚ))

/-- Extension of scalars commutes with the genuine subspace quotient.
The comparison is complex-linear, including multiplication on the left tensor factor. -/
def complexGradedQuotientEquiv (P Q : Submodule ℚ V) :
    (ℂ ⊗[ℚ] GradedQuotient P Q) ≃ₗ[ℂ]
      ((ℂ ⊗[ℚ] P) ⧸ complexExtendedDenominator P Q) :=
  TensorProduct.AlgebraTensorModule.tensorQuotientEquiv ℂ ℚ ℂ
    (relativeSubspace P Q)

@[simp] theorem complexGradedQuotientEquiv_tmul (P Q : Submodule ℚ V)
    (z : ℂ) (x : P) :
    complexGradedQuotientEquiv P Q (z ⊗ₜ[ℚ] gradedClass P Q x) =
      (complexExtendedDenominator P Q).mkQ (z ⊗ₜ[ℚ] x) := rfl

@[simp] theorem complexGradedQuotientEquiv_symm_tmul (P Q : Submodule ℚ V)
    (z : ℂ) (x : P) :
    (complexGradedQuotientEquiv P Q).symm
      ((complexExtendedDenominator P Q).mkQ (z ⊗ₜ[ℚ] x)) =
      z ⊗ₜ[ℚ] gradedClass P Q x := rfl

end CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge
open scoped TensorProduct
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Canonical complex-linear projection onto the complexified rational graded piece. -/
def complexGradedProjection (P Q : Submodule ℚ V) :
    (ℂ ⊗[ℚ] P) →ₗ[ℂ] (ℂ ⊗[ℚ] GradedQuotient P Q) :=
  (complexGradedQuotientEquiv P Q).symm.toLinearMap.comp
    (complexExtendedDenominator P Q).mkQ

@[simp] theorem complexGradedProjection_tmul (P Q : Submodule ℚ V)
    (z : ℂ) (x : P) :
    complexGradedProjection P Q (z ⊗ₜ[ℚ] x) =
      z ⊗ₜ[ℚ] gradedClass P Q x := rfl

theorem complexGradedProjection_surjective (P Q : Submodule ℚ V) :
    Function.Surjective (complexGradedProjection P Q) :=
  (complexGradedQuotientEquiv P Q).symm.surjective.comp
    (Submodule.mkQ_surjective (complexExtendedDenominator P Q))

/-- This projection is exactly extension of scalars of the rational quotient projection. -/
theorem complexGradedProjection_eq_baseChange (P Q : Submodule ℚ V) :
    complexGradedProjection P Q = (gradedClass P Q).baseChange ℂ := by
  ext
  rfl

end CodexAIGC.MixedHodge


