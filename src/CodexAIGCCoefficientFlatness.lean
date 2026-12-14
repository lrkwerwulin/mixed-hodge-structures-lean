import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Flat.Localization


/-! Scalar extension to a field containing the coefficient domain is genuinely flat. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Coefficient

/-- No Noetherian or torsion-free condition on the source module is required. -/
theorem field_flat_over_subring (R K : Type*) [CommRing R] [Field K]
    [Algebra R K] [FaithfulSMul R K] : Module.Flat R K := by
  letI : IsDomain R := IsDomain.of_faithfulSMul R K
  letI : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  letI : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  letI : Module.Flat R (FractionRing R) := IsLocalization.flat (FractionRing R) (nonZeroDivisors R)
  exact Module.Flat.trans R (FractionRing R) K

theorem real_flat_over_subring (R : Subring ℝ) : Module.Flat R ℝ :=
  field_flat_over_subring R ℝ

section Exactness
open scoped TensorProduct
variable {R K V U T : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]
  [AddCommGroup T] [Module R T]

theorem baseChange_exact {f : V →ₗ[R] U} {g : U →ₗ[R] T} (h : Function.Exact f g) :
    Function.Exact (f.baseChange K) (g.baseChange K) := by
  letI := field_flat_over_subring R K
  exact Module.Flat.lTensor_exact K h

theorem baseChange_injective (f : V →ₗ[R] U) (h : Function.Injective f) :
    Function.Injective (f.baseChange K) := by
  letI := field_flat_over_subring R K
  exact Module.Flat.lTensor_preserves_injective_linearMap (M:=K) f h

theorem kernel_embedding_range (f : V →ₗ[R] U) :
    LinearMap.range ((LinearMap.ker f).subtype.baseChange K)=LinearMap.ker (f.baseChange K) :=
  (LinearMap.exact_iff.mp (baseChange_exact (K:=K) f.exact_subtype_ker_map)).symm

theorem quotient_projection_kernel (P : Submodule R V) :
    LinearMap.ker (P.mkQ.baseChange K)=LinearMap.range (P.subtype.baseChange K) :=
  LinearMap.exact_iff.mp (baseChange_exact (K:=K) (LinearMap.exact_subtype_mkQ P))

omit [FaithfulSMul R K] in
theorem baseChange_map (f : V →ₗ[R] U) (P : Submodule R V) :
    (P.map f).baseChange K = (P.baseChange K).map (f.baseChange K) := by
  rw [Submodule.baseChange_eq_span,Submodule.baseChange_eq_span,Submodule.map_span]
  apply congrArg (Submodule.span K)
  ext x
  constructor
  · rintro ⟨y,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨1 ⊗ₜ[R] v,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨y,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨f v,⟨v,hv,rfl⟩,rfl⟩

omit [FaithfulSMul R K] in
theorem range_embedding_range (f : V →ₗ[R] U) :
    LinearMap.range ((LinearMap.range f).subtype.baseChange K)=LinearMap.range (f.baseChange K) := by
  change (LinearMap.range f).baseChange K = _
  simpa using baseChange_map (K:=K) f (⊤ : Submodule R V)
end Exactness
end CodexAIGC.MixedHodge.Coefficient