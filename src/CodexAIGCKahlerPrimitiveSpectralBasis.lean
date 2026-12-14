import CodexAIGCKahlerPrimitiveSpectralLayers
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The genuine real primitive decomposition supplies a true eigenbasis for
L Lambda on each actual exterior degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem frameComposite_preserves_degree (b : PairedFrame n M) (k : ℕ)
    {x : ExteriorAlgebra ℝ M} (hx : x ∈ (⋀[ℝ]^k M)) :
    frameLefschetzRaising b (frameLefschetzLowering b x) ∈ (⋀[ℝ]^k M) := by
  rw [← frame_primitive_layers_span b k] at hx
  refine Submodule.iSup_induction _
    (motive := fun x => frameLefschetzRaising b (frameLefschetzLowering b x) ∈ (⋀[ℝ]^k M))
    hx (fun r y hy => ?_) (by simp) ?_
  · rw [framePrimitiveRaisingLayer_spectral b k r hy]
    apply (⋀[ℝ]^k M).smul_mem
    have hinc : framePrimitiveRaisingLayer b k r ≤ (⋀[ℝ]^k M) := by
      rw [← frame_primitive_layers_span b k]
      exact le_iSup _ r
    exact hinc hy
  · intro y z hy hz
    simpa only [map_add] using (⋀[ℝ]^k M).add_mem hy hz

def degreeLefschetzComposite (b : PairedFrame n M) (k : ℕ) :
    Module.End ℝ (⋀[ℝ]^k M) :=
  ((frameLefschetzRaising b).comp (frameLefschetzLowering b)).restrict
    (fun _ hx => frameComposite_preserves_degree b k hx)

@[simp] theorem degreeLefschetzComposite_coe (b : PairedFrame n M) (k : ℕ)
    (x : ⋀[ℝ]^k M) :
    (degreeLefschetzComposite b k x : ExteriorAlgebra ℝ M) =
      frameLefschetzRaising b (frameLefschetzLowering b x) := rfl

def primitiveLayerIndex (n k : ℕ) := {r : ℕ | (k:ℝ)-(n:ℝ) ≤ (r:ℝ)}
def primitiveLayerInDegree (b : PairedFrame n M) (k : ℕ) (r : primitiveLayerIndex n k) :
    Submodule ℝ (⋀[ℝ]^k M) :=
  (framePrimitiveRaisingLayer b k r.val).comap (⋀[ℝ]^k M).subtype

def primitiveCollectedBasisIndex (b : PairedFrame n M) (k : ℕ) :=
  Σ r : primitiveLayerIndex n k,Fin (Module.finrank ℝ (primitiveLayerInDegree b k r))

def primitiveCollectedBasis (b : PairedFrame n M) (k : ℕ) :
    Module.Basis (primitiveCollectedBasisIndex b k) ℝ (⋀[ℝ]^k M) := by
  classical
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) := b.ExteriorAlgebra.finiteDimensional_of_finite
  letI (r : primitiveLayerIndex n k) : Module.Free ℝ (primitiveLayerInDegree b k r) :=
    Module.Free.of_divisionRing ℝ (primitiveLayerInDegree b k r)
  exact (frame_primitive_decomposition b k).collectedBasis
    (fun r => Module.finBasis ℝ (primitiveLayerInDegree b k r))

theorem primitiveCollectedBasis_mem (b : PairedFrame n M) (k : ℕ)
    (i : primitiveCollectedBasisIndex b k) :
    primitiveCollectedBasis b k i ∈ primitiveLayerInDegree b k i.1 := by
  classical
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) := b.ExteriorAlgebra.finiteDimensional_of_finite
  letI (r : primitiveLayerIndex n k) : Module.Free ℝ (primitiveLayerInDegree b k r) :=
    Module.Free.of_divisionRing ℝ (primitiveLayerInDegree b k r)
  exact (frame_primitive_decomposition b k).collectedBasis_mem
    (fun r => Module.finBasis ℝ (primitiveLayerInDegree b k r)) i

theorem primitiveCollectedBasis_spectral (b : PairedFrame n M) (k : ℕ)
    (i : primitiveCollectedBasisIndex b k) :
    degreeLefschetzComposite b k (primitiveCollectedBasis b k i) =
      primitiveLayerEigenvalue n k i.1.val • primitiveCollectedBasis b k i := by
  apply Subtype.ext
  exact framePrimitiveRaisingLayer_spectral b k i.1.val (primitiveCollectedBasis_mem b k i)

end CodexAIGC.MixedHodge.KahlerCovectorOperators