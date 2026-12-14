import CodexAIGCKahlerPrimitiveSpectralBasis
import CodexAIGCBasisGroupedSubspaces
import Mathlib.LinearAlgebra.TensorProduct.Decomposition

/-! Actual complexified primitive layers retain their internal decomposition
and diagonalize the genuinely complexified L Lambda operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def complexPrimitiveLayerInDegree (b : PairedFrame n M) (k : ℕ)
    (r : primitiveLayerIndex n k) : Submodule ℂ (Carrier (⋀[ℝ]^k M)) :=
  (primitiveLayerInDegree b k r).baseChange ℂ

theorem complexPrimitiveLayers_internal (b : PairedFrame n M) (k : ℕ) :
    DirectSum.IsInternal (complexPrimitiveLayerInDegree b k) := by
  classical
  exact DirectSum.IsInternal.baseChange (ℳ := primitiveLayerInDegree b k) (S := ℂ)
    (frame_primitive_decomposition b k)

def complexPrimitiveCollectedBasis (b : PairedFrame n M) (k : ℕ) :
    Module.Basis (primitiveCollectedBasisIndex b k) ℂ (Carrier (⋀[ℝ]^k M)) :=
  (primitiveCollectedBasis b k).baseChange ℂ

theorem degreeLefschetzComposite_spectral (b : PairedFrame n M) (k : ℕ)
    (r : primitiveLayerIndex n k) {x : ⋀[ℝ]^k M}
    (hx : x ∈ primitiveLayerInDegree b k r) :
    degreeLefschetzComposite b k x = primitiveLayerEigenvalue n k r.val • x := by
  apply Subtype.ext
  exact framePrimitiveRaisingLayer_spectral b k r.val hx

private theorem tmul_real_smul {k : ℕ} (a : ℝ) (x : ⋀[ℝ]^k M) :
    (1:ℂ) ⊗ₜ[ℝ] (a • x) = (a:ℂ) • ((1:ℂ) ⊗ₜ[ℝ] x) := by
  rw [TensorProduct.tmul_smul,← algebraMap_smul ℂ a ((1:ℂ) ⊗ₜ[ℝ] x)]
  rfl

theorem complexPrimitiveCollectedBasis_spectral (b : PairedFrame n M) (k : ℕ)
    (i : primitiveCollectedBasisIndex b k) :
    (degreeLefschetzComposite b k).baseChange ℂ (complexPrimitiveCollectedBasis b k i) =
      (primitiveLayerEigenvalue n k i.1.val : ℂ) • complexPrimitiveCollectedBasis b k i := by
  simp only [complexPrimitiveCollectedBasis,Module.Basis.baseChange_apply,
    LinearMap.baseChange_tmul,primitiveCollectedBasis_spectral]
  exact tmul_real_smul _ _

theorem complexPrimitiveLayer_le_eigenspace (b : PairedFrame n M) (k : ℕ)
    (r : primitiveLayerIndex n k) :
    complexPrimitiveLayerInDegree b k r ≤
      Module.End.eigenspace ((degreeLefschetzComposite b k).baseChange ℂ)
        (primitiveLayerEigenvalue n k r.val : ℂ) := by
  rw [complexPrimitiveLayerInDegree,Submodule.baseChange_eq_span]
  apply Submodule.span_le.mpr
  rintro y ⟨x,hx,rfl⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change (degreeLefschetzComposite b k).baseChange ℂ ((1:ℂ) ⊗ₜ[ℝ] x) = _
  rw [LinearMap.baseChange_tmul,degreeLefschetzComposite_spectral b k r hx]
  exact tmul_real_smul _ _

theorem complexPrimitiveLayer_eq_eigenspace (b : PairedFrame n M) (k : ℕ)
    (r : primitiveLayerIndex n k) :
    complexPrimitiveLayerInDegree b k r =
      Module.End.eigenspace ((degreeLefschetzComposite b k).baseChange ℂ)
        (primitiveLayerEigenvalue n k r.val : ℂ) := by
  classical
  have hinj : Function.Injective (fun r : primitiveLayerIndex n k =>
      (primitiveLayerEigenvalue n k r.val : ℂ)) := by
    intro a c h
    exact primitiveLayerEigenvalue_injective n k (Complex.ofReal_injective h)
  exact PiTensorFamilies.family_eq_of_le_of_span _ _
    ((Module.End.eigenspaces_iSupIndep ((degreeLefschetzComposite b k).baseChange ℂ)).comp hinj)
    (complexPrimitiveLayer_le_eigenspace b k)
    (complexPrimitiveLayers_internal b k).submodule_iSup_eq_top r

end CodexAIGC.MixedHodge.KahlerCovectorOperators