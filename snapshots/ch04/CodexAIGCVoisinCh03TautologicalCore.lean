import CodexAIGCVoisinCh03ProjectiveManifold
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! The native holomorphic tautological line bundle on projective
space, constructed from its actual normalized affine generators.
The transition functions, cocycle identities and holomorphic regularity
are proved. Its continuous complex dual is Definition 3.15's O(1). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff

namespace CodexAIGC.Voisin.Ch03

theorem projectiveNormalize_eq_affine {n : ℕ} (i : Fin (n+1)) (p : ComplexProjectiveSpace n)
    (hp : p ∈ projectiveChartSource i) :
    projectiveNormalize i p = affineProjectiveVector i (projectiveChartFunction i p) := by
  symm
  simp only [affineProjectiveVector,projectiveChartFunction,Fin.insertNth_removeNth]
  exact Function.update_eq_self_iff.mpr ((projectiveChartSource_iff i p).mp hp).symm

theorem projectiveChartFunction_holomorphic {n : ℕ} (i : Fin (n+1)) :
    ContMDiffOn 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞
      (projectiveChartFunction i) (projectiveChartSource i) :=
  contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (projectiveChartHomeomorph_mem_atlas i))

theorem projectiveNormalize_holomorphic {n : ℕ} (i : Fin (n+1)) :
    ContMDiffOn 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ,Fin (n+1) → ℂ) ∞
      (projectiveNormalize i) (projectiveChartSource i) := by
  have h := (affineProjectiveVector_contDiff i).contMDiff.comp_contMDiffOn
    (projectiveChartFunction_holomorphic i)
  exact h.congr (fun p hp => projectiveNormalize_eq_affine i p hp)

def projectiveLineTransition {n : ℕ} (i j : Fin (n+1)) (p : ComplexProjectiveSpace n) : ℂ →L[ℂ] ℂ :=
  projectiveNormalize i p j • ContinuousLinearMap.id ℂ ℂ

theorem projectiveLineTransition_holomorphic {n : ℕ} (i j : Fin (n+1)) :
    ContMDiffOn 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ,ℂ →L[ℂ] ℂ) ∞
      (projectiveLineTransition i j) (projectiveChartSource i ∩ projectiveChartSource j) := by
  have h : ContMDiffOn 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ) ∞
      (fun p => projectiveNormalize i p j) (projectiveChartSource i) :=
    (ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).contMDiff.comp_contMDiffOn
      (projectiveNormalize_holomorphic i)
  exact (h.mono inter_subset_left).smul contMDiffOn_const

def tautologicalLineCore (n : ℕ) : VectorBundleCore ℂ (ComplexProjectiveSpace n) ℂ (Fin (n+1)) where
  baseSet := projectiveChartSource
  isOpen_baseSet i := (projectiveChartHomeomorph i).open_source
  indexAt p := Classical.choose (projectiveChartSource_cover p)
  mem_baseSet_at p := Classical.choose_spec (projectiveChartSource_cover p)
  coordChange := projectiveLineTransition
  coordChange_self i p hp v := by
    change projectiveNormalize i p i * v = v
    rw [(projectiveChartSource_iff i p).mp hp,one_mul]
  continuousOn_coordChange i j := (projectiveLineTransition_holomorphic i j).continuousOn
  coordChange_comp i j k p hp v := by
    have hi : p.rep i ≠ 0 := hp.1.1
    have hj : p.rep j ≠ 0 := hp.1.2
    change ((p.rep j)⁻¹ * p.rep k) * (((p.rep i)⁻¹ * p.rep j) * v) =
      ((p.rep i)⁻¹ * p.rep k) * v
    field_simp

instance tautologicalLineCore_holomorphic (n : ℕ) :
    (tautologicalLineCore n).IsContMDiff 𝓘(ℂ,Fin n → ℂ) ∞ where
  contMDiffOn_coordChange := projectiveLineTransition_holomorphic

abbrev TautologicalLineFiber (n : ℕ) := (tautologicalLineCore n).Fiber

theorem tautologicalLine_holomorphic (n : ℕ) :
    ContMDiffVectorBundle ∞ ℂ (TautologicalLineFiber n) 𝓘(ℂ,Fin n → ℂ) := inferInstance

/-- Definition 3.15: the complex dual of the holomorphic tautological line bundle. -/
abbrev ProjectiveOOneFiber (n : ℕ) (p : ComplexProjectiveSpace n) :=
  TautologicalLineFiber n p →L[ℂ] ℂ

theorem projectiveOOne_holomorphic (n : ℕ) :
    ContMDiffVectorBundle ∞ (ℂ →L[ℂ] ℂ) (ProjectiveOOneFiber n) 𝓘(ℂ,Fin n → ℂ) := by
  change ContMDiffVectorBundle ∞ (ℂ →L[ℂ] ℂ)
    (fun p : ComplexProjectiveSpace n => TautologicalLineFiber n p →L[ℂ] Bundle.Trivial (ComplexProjectiveSpace n) ℂ p)
    𝓘(ℂ,Fin n → ℂ)
  infer_instance

end CodexAIGC.Voisin.Ch03
