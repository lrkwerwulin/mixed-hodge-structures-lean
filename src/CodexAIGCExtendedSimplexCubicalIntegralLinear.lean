import CodexAIGCExtendedSimplexCubicalIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The actual cubical coefficient is smooth on its own neighborhood.
Compactness of the closed cube proves integrability and hence genuine
linearity of the previously defined Bochner simplex integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open Set MeasureTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def ExtendedSimplex.cubeCoefficient {n : ℕ} (s : ExtendedSimplex (M := M) I n)
    (α : SmoothForm (M := M) I n) : (Fin n → ℝ) → ℝ :=
  fun x => modelNativeFormExtension s.cubeDomain n (s.cubeForm α) x
    (fun i : Fin n => Pi.single i 1)

lemma ExtendedSimplex.cubeCoefficient_contDiffOn {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (α : SmoothForm (M := M) I n) :
    ContDiffOn ℝ ∞ (s.cubeCoefficient α) s.cubeDomain :=
  (ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ
    (fun i : Fin n => Pi.single i 1)).contDiff.fun_comp_contDiffOn
      (modelNativeFormExtension_contDiffOn s.cubeDomain n (s.cubeForm α))

omit [IsManifold I ∞ M] in
lemma ExtendedSimplex.unitCubeBox_Icc_subset_cubeDomain {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) :
    (unitCubeBox n).Icc ⊆ (s.cubeDomain : Set (Fin n → ℝ)) := by
  intro x hx
  change (0 : Fin n → ℝ) ≤ x ∧ x ≤ 1 at hx
  exact s.unitCube_mem_cubeDomain x (fun j => ⟨hx.1 j,hx.2 j⟩)

lemma ExtendedSimplex.cubeCoefficient_integrable {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (α : SmoothForm (M := M) I n) :
    IntegrableOn (s.cubeCoefficient α) (unitCubeBox n : Set (Fin n → ℝ)) :=
  (((s.cubeCoefficient_contDiffOn α).continuousOn.mono
    s.unitCubeBox_Icc_subset_cubeDomain).integrableOn_compact
      (unitCubeBox n).isCompact_Icc).mono_set BoxIntegral.Box.coe_subset_Icc

def ExtendedSimplex.cubeCoefficientLinear {n : ℕ} (s : ExtendedSimplex (M := M) I n) :
    SmoothForm (M := M) I n →ₗ[ℝ] ((Fin n → ℝ) → ℝ) where
  toFun := s.cubeCoefficient
  map_add' α β := by
    classical
    funext x
    by_cases hx : x ∈ s.cubeDomain
    · simp only [Pi.add_apply,ExtendedSimplex.cubeCoefficient,
        modelNativeFormExtension,dif_pos hx]
      rfl
    · simp [ExtendedSimplex.cubeCoefficient,modelNativeFormExtension,hx]
  map_smul' c α := by
    classical
    funext x
    by_cases hx : x ∈ s.cubeDomain
    · simp only [Pi.smul_apply,RingHom.id_apply,ExtendedSimplex.cubeCoefficient,
        modelNativeFormExtension,dif_pos hx]
      rfl
    · simp [ExtendedSimplex.cubeCoefficient,modelNativeFormExtension,hx]

def ExtendedSimplex.cubeIntegralLinear {n : ℕ} (s : ExtendedSimplex (M := M) I n) :
    SmoothForm (M := M) I n →ₗ[ℝ] ℝ where
  toFun := s.cubeIntegral
  map_add' α β := by
    change (∫ x in (unitCubeBox n : Set (Fin n → ℝ)),
      (s.cubeCoefficientLinear (α+β)) x) = _
    simp only [map_add,Pi.add_apply]
    exact integral_add (s.cubeCoefficient_integrable α) (s.cubeCoefficient_integrable β)
  map_smul' c α := by
    change (∫ x in (unitCubeBox n : Set (Fin n → ℝ)),
      (s.cubeCoefficientLinear (c • α)) x) = _
    simp only [map_smul,Pi.smul_apply]
    exact integral_smul c _

end CodexAIGC.MixedHodge.SmoothSingular
