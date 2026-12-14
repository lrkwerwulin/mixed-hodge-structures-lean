import CodexAIGCManifoldCoefficientForms

/-! Fixed continuous real-linear changes of coefficient space preserve the
native smooth alternating-cotangent section, by actual coordinate identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem coefficient_inCoordinates_postcompose {n : ℕ} (L : F →L[ℝ] G)
    (x₀ x : M) (a : CoefficientFormFiber I F n x) :
    ContinuousAlternatingMap.inCoordinates
      (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M G) E G x₀ x x₀ x
      (L.compContinuousAlternatingMap a) =
    L.compContinuousAlternatingMap (ContinuousAlternatingMap.inCoordinates
      (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M F) E F x₀ x x₀ x a) := by
  ext v
  simp [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe]

theorem coefficientPostcompose_contMDiff {n : ℕ} (L : F →L[ℝ] G)
    (α : SmoothCoefficientForm (M := M) I F n) :
    ContMDiff I (I.prod 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] G)) ∞
      (fun x => Bundle.TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] G) x
        (L.compContinuousAlternatingMap (α x))) := by
  intro x
  have hα := (contMDiffAt_continuousAlternatingMap_bundle _).mp (α.contMDiff x)
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨hα.1, ?_⟩
  simp_rw [coefficient_inCoordinates_postcompose]
  have hL : ContDiff ℝ ∞
      (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin n) L) :=
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin n) L).contDiff
  exact hL.contDiffAt.comp_contMDiffAt hα.2

def coefficientPostcompose {n : ℕ} (L : F →L[ℝ] G) :
    SmoothCoefficientForm (M := M) I F n →ₗ[ℝ]
      SmoothCoefficientForm (M := M) I G n where
  toFun α := ⟨fun x => L.compContinuousAlternatingMap (α x),
    coefficientPostcompose_contMDiff I L α⟩
  map_add' α β := by
    apply ContMDiffSection.ext
    intro x
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ
      (TangentSpace I x) F G (Fin n) L).map_add (α x) (β x)
  map_smul' c α := by
    apply ContMDiffSection.ext
    intro x
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ
      (TangentSpace I x) F G (Fin n) L).map_smul c (α x)

@[simp] theorem coefficientPostcompose_apply {n : ℕ} (L : F →L[ℝ] G)
    (α : SmoothCoefficientForm (M := M) I F n) (x : M)
    (v : Fin n → TangentSpace I x) : coefficientPostcompose I L α x v = L (α x v) := rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
