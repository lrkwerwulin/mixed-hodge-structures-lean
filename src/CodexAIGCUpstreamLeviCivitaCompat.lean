/-
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Released under Apache 2.0 license; see CodexAIGC.UpstreamHodgeStar.LICENSE.
Authors: Patrick Massot, Michael Rothgang, Heather Macbeth
-/
/- Local compatibility backport, prepared/unverified. Upstream PR #36845,
head b65c4c4436b12b6ffad7c2c7fcd8aa5c297569aa.
https://github.com/leanprover-community/mathlib4/pull/36845
Original proof attribution retained. Shared mathlib pin is unchanged. -/import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle FiberBundle Function
open scoped Manifold ContDiff

section EvalSections
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, Module 𝕜 (V x)] [FiberBundle F V]

lemma VectorBundle.injective_eval_mdifferentiableAt_sec
    (W : Type*) [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] (x : M) :
    Function.Injective (fun A : V x →L[𝕜] W ↦
      fun (Z : Π x, V x) (_ : MDiffAt (T% Z) x) ↦ A (Z x)) := by
  intro X X' h
  ext σ₀
  simpa using congr($h (extend F σ₀) (mdifferentiableAt_extend ..))

lemma VectorBundle.injective_eval_contMDiffAt_sec {n : ℕ∞ω}
    (W : Type*) [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] (x : M) :
    Function.Injective (fun A : V x →L[𝕜] W ↦
      fun (Z : Π x, V x) (_ : CMDiffAt n (T% Z) x) ↦ A (Z x)) := by
  intro X X' h
  ext σ₀
  simpa using congr($h (extend F σ₀) (contMDiffAt_extend' ..))
end EvalSections

section VectorFields
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

lemma injective_eval_mdifferentiableAt_vectorField
    (V : Type*) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] (x : M) :
    Function.Injective (fun A : TangentSpace I x →L[𝕜] V ↦
      fun (Z : Π x, TangentSpace I x) (_ : MDiffAt (T% Z) x) ↦ A (Z x)) :=
  VectorBundle.injective_eval_mdifferentiableAt_sec I E (TangentSpace I) V x

lemma injective_eval_contMDiffAt_vectorField {n : ℕ∞ω}
    (V : Type*) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] (x : M)
    :
    Function.Injective (fun A : TangentSpace I x →L[𝕜] V ↦
      fun (Z : Π x, TangentSpace I x) (_ : CMDiffAt n (T% Z) x) ↦ A (Z x)) :=
  VectorBundle.injective_eval_contMDiffAt_sec I E (TangentSpace I) V x
end VectorFields

section FiniteTangent
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
instance [FiniteDimensional 𝕜 E] {x : M} : FiniteDimensional 𝕜 (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional 𝕜 E)
end FiniteTangent

section CompleteFiber
variable {R : Type*} [NontriviallyNormedField R]
  {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace R F]
lemma VectorBundle.completeSpace [CompleteSpace F]
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, UniformSpace (E x)]
    [∀ x, IsUniformAddGroup (E x)] [FiberBundle F E] [VectorBundle R F E] (b : B) :
    CompleteSpace (E b) := by
  let e := VectorBundle.continuousLinearEquivAt R F E b
  rwa [completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding]
end CompleteFiber

section CompleteTangent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
instance [CompleteSpace E] {x : M} : CompleteSpace (TangentSpace I x) :=
  VectorBundle.completeSpace (R := ℝ) (F := E) (TangentSpace I) x
end CompleteTangent

attribute [to_fun mdifferentiableAt_fun_add_section] mdifferentiableAt_add_section
attribute [to_fun] MDifferentiableAt.smul_section


