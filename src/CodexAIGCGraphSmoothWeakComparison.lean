import CodexAIGCGraphSmoothCoreCohomology

/-! Prepared/unverified. The canonical map from the actual smooth/core quotient
to the actual weak quotient, identified with a derived linear equivalence.
All geometric smoothness/elliptic regularity premises remain external. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GraphHilbertComplex.Data
open CodexAIGC.MixedHodge.CompactResolvent
variable {X Y Z E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable (C : Data X Y Z E F G)

def smoothWeakCycleInclusion (S : Submodule ℝ X) : C.smoothCycles S →ₗ[ℝ] C.weakCycles :=
  (C.smoothCycles S).inclusion inf_le_right

def smoothWeakComparison (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap) :
    C.SmoothCohomology S P hin →ₗ[ℝ] C.WeakCohomology :=
  (C.smoothBoundaries S P hin).liftQ
    (C.weakBoundaries.mkQ.comp (C.smoothWeakCycleInclusion S)) (by
      intro y hy
      obtain ⟨v, hv⟩ := hy
      change C.weakBoundaries.mkQ (C.smoothWeakCycleInclusion S y) = 0
      apply (Submodule.Quotient.mk_eq_zero C.weakBoundaries).mpr
      refine ⟨(v : Z), ?_⟩
      apply Subtype.ext
      change C.incomingDifferential (v : Z) = (y : E)
      exact congrArg Subtype.val hv)

lemma smoothWeakComparison_harmonic (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S)
    (h : LinearMap.ker C.laplacian.toLinearMap) :
    C.smoothWeakComparison S P hin (C.harmonicSmoothClass S P hin hreg h) =
      C.harmonicWeakClass h := rfl

variable [CompleteSpace E]

def smoothWeakCohomologyEquiv (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S)
    (hδ : ∀ x ∈ S, C.codifferential x ∈ P)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    C.SmoothCohomology S P hin ≃ₗ[ℝ] C.WeakCohomology :=
  (C.harmonicSmoothCohomologyEquiv S P hin hreg hδ A hA hc).symm.trans
    (C.harmonicWeakCohomologyEquiv A hA hc)

/-- The derived equivalence is exactly the canonical inclusion-on-classes map. -/
lemma smoothWeakComparison_eq_equiv (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S)
    (hδ : ∀ x ∈ S, C.codifferential x ∈ P)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    C.smoothWeakComparison S P hin =
      (C.smoothWeakCohomologyEquiv S P hin hreg hδ A hA hc).toLinearMap := by
  apply LinearMap.ext
  intro z
  obtain ⟨h, rfl⟩ := C.harmonicSmoothClass_surjective S P hin hreg hδ A hA hc z
  change C.smoothWeakComparison S P hin (C.harmonicSmoothClass S P hin hreg h) =
    C.harmonicWeakCohomologyEquiv A hA hc
      ((C.harmonicSmoothCohomologyEquiv S P hin hreg hδ A hA hc).symm
        ((C.harmonicSmoothCohomologyEquiv S P hin hreg hδ A hA hc) h))
  rw [LinearEquiv.symm_apply_apply]
  exact C.smoothWeakComparison_harmonic S P hin hreg h

 theorem finiteDimensional_smoothCohomology (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S)
    (hδ : ∀ x ∈ S, C.codifferential x ∈ P)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    FiniteDimensional ℝ (C.SmoothCohomology S P hin) := by
  letI := C.finiteDimensional_weakCohomology A hA hc
  exact FiniteDimensional.of_injective
    (C.smoothWeakCohomologyEquiv S P hin hreg hδ A hA hc).toLinearMap
    (C.smoothWeakCohomologyEquiv S P hin hreg hδ A hA hc).injective

end CodexAIGC.MixedHodge.GraphHilbertComplex.Data

