import CodexAIGCExteriorMetricAdjoint
import CodexAIGCKahlerDegreeBrackets

/-! The reverse contraction pair, and its actual finite sum Λ, are the
metric adjoints of the wedge pair and L. All adjointness is derived. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open ExteriorCreationContraction ExteriorFrameMetric
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def degreePairRaising (b : PairedFrame n M) (a : Fin n) (k : ℕ) :
    (⋀[ℝ]^k M) →ₗ[ℝ] (⋀[ℝ]^(k + 2) M) :=
  (degreeCreation (b (a, 0)) (k + 1)).comp (degreeCreation (b (a, 1)) k)

def degreePairLowering (b : PairedFrame n M) (a : Fin n) (k : ℕ) :
    (⋀[ℝ]^(k + 2) M) →ₗ[ℝ] (⋀[ℝ]^k M) :=
  (degreeContraction (b.coord (a, 1)) k).comp
    (degreeContraction (b.coord (a, 0)) (k + 1))

theorem degreePair_adjoint (b : PairedFrame n M) (a : Fin n) (k : ℕ)
    (x : ⋀[ℝ]^k M) (y : ⋀[ℝ]^(k + 2) M) :
    exteriorMetric b (k + 2) (degreePairRaising b a k x) y =
      exteriorMetric b k x (degreePairLowering b a k y) := by
  simp only [degreePairRaising, degreePairLowering, LinearMap.comp_apply]
  rw [metric_creation_contraction, metric_creation_contraction,
    basisMetric_basis_coord, basisMetric_basis_coord]

def degreeLefschetzRaising (b : PairedFrame n M) (k : ℕ) :
    (⋀[ℝ]^k M) →ₗ[ℝ] (⋀[ℝ]^(k + 2) M) := ∑ a, degreePairRaising b a k

def degreeLefschetzLowering (b : PairedFrame n M) (k : ℕ) :
    (⋀[ℝ]^(k + 2) M) →ₗ[ℝ] (⋀[ℝ]^k M) := ∑ a, degreePairLowering b a k

theorem degreeLefschetz_adjoint (b : PairedFrame n M) (k : ℕ)
    (x : ⋀[ℝ]^k M) (y : ⋀[ℝ]^(k + 2) M) :
    exteriorMetric b (k + 2) (degreeLefschetzRaising b k x) y =
      exteriorMetric b k x (degreeLefschetzLowering b k y) := by
  simp only [degreeLefschetzRaising, degreeLefschetzLowering, LinearMap.sum_apply,
    map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact degreePair_adjoint b a k x y

@[simp] theorem degreeLefschetzRaising_coe (b : PairedFrame n M) (k : ℕ)
    (x : ⋀[ℝ]^k M) :
    (degreeLefschetzRaising b k x : ExteriorAlgebra ℝ M) = frameLefschetzRaising b x := by
  simp only [degreeLefschetzRaising, frameLefschetzRaising, LinearMap.sum_apply,
    Submodule.coe_sum, degreePairRaising, LinearMap.comp_apply]
  rfl

@[simp] theorem degreeLefschetzLowering_coe (b : PairedFrame n M) (k : ℕ)
    (y : ⋀[ℝ]^(k + 2) M) :
    (degreeLefschetzLowering b k y : ExteriorAlgebra ℝ M) = frameLefschetzLowering b y := by
  simp only [degreeLefschetzLowering, frameLefschetzLowering, LinearMap.sum_apply,
    Submodule.coe_sum, degreePairLowering, LinearMap.comp_apply]
  rfl

end CodexAIGC.MixedHodge.KahlerCovectorOperators