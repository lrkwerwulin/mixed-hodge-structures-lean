import CodexAIGCKahlerComplexFrame
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! An actual scalar-extension comparison of exterior powers, built from the
same genuine alternating basis on both sides. The generator formula below is
for the ordered basis wedges; arbitrary multilinear compatibility remains a
separate proof. Prepared source, not yet compiled. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open RealComplexification
variable {M I : Type*} [AddCommGroup M] [Module ℝ M] [LinearOrder I]

/-- Actual complex linear comparison between complexification of a real
exterior power and the complex exterior power of the complexification. -/
def exteriorComplexificationBasisEquiv (b : Module.Basis I ℝ M) (k : ℕ) :
    Carrier (⋀[ℝ]^k M) ≃ₗ[ℂ] (⋀[ℂ]^k (Carrier M)) :=
  ((b.exteriorPower k).baseChange ℂ).equiv ((b.baseChange ℂ).exteriorPower k)
    (Equiv.refl _)

/-- The comparison sends the actual real ordered basis wedge to the same
ordered wedge of the actual complexified basis vectors. -/
theorem exteriorComplexificationBasisEquiv_basis (b : Module.Basis I ℝ M) (k : ℕ)
    (s : Set.powersetCard I k) :
    exteriorComplexificationBasisEquiv b k (1 ⊗ₜ[ℝ] (b.exteriorPower k s)) =
      (b.baseChange ℂ).exteriorPower k s := by
  rw [← Module.Basis.baseChange_apply]
  exact Module.Basis.equiv_apply _ _ _ _

/-- The inverse is the actual scalar extension on ordered basis wedges. -/
theorem exteriorComplexificationBasisEquiv_symm_basis (b : Module.Basis I ℝ M) (k : ℕ)
    (s : Set.powersetCard I k) :
    (exteriorComplexificationBasisEquiv b k).symm ((b.baseChange ℂ).exteriorPower k s) =
      1 ⊗ₜ[ℝ] (b.exteriorPower k s) := by
  apply (exteriorComplexificationBasisEquiv b k).injective
  rw [LinearEquiv.apply_symm_apply, exteriorComplexificationBasisEquiv_basis]


/-- The genuine real alternating map obtained by complexifying each argument. -/
def complexifiedWedgeAlternating (k : ℕ) :
    M [⋀^Fin k]→ₗ[ℝ] (⋀[ℂ]^k (Carrier M)) where
  toMultilinearMap := ((exteriorPower.ιMulti ℂ k).toMultilinearMap.restrictScalars ℝ).compLinearMap (fun _ => TensorProduct.mk ℝ ℂ M 1)
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    exact (exteriorPower.ιMulti ℂ k).map_eq_zero_of_eq
      (fun a => (1 : ℂ) ⊗ₜ[ℝ] v a) (congrArg (fun x => (1 : ℂ) ⊗ₜ[ℝ] x) hij) hne

/-- Universal real-linear map from the actual real alternating quotient. -/
def complexifiedRealWedge (k : ℕ) : (⋀[ℝ]^k M) →ₗ[ℝ] (⋀[ℂ]^k (Carrier M)) :=
  exteriorPower.alternatingMapLinearEquiv (complexifiedWedgeAlternating (M := M) k)

@[simp] theorem complexifiedRealWedge_ιMulti (k : ℕ) (v : Fin k → M) :
    complexifiedRealWedge k (exteriorPower.ιMulti ℝ k v) =
      exteriorPower.ιMulti ℂ k (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) := by
  simp only [complexifiedRealWedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The canonical complex-linear scalar extension of the universal wedge map. -/
def exteriorComplexificationCanonical (k : ℕ) :
    Carrier (⋀[ℝ]^k M) →ₗ[ℂ] (⋀[ℂ]^k (Carrier M)) :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℂ
    ((⋀[ℝ]^k M) →ₗ[ℝ] (⋀[ℂ]^k (Carrier M))) (complexifiedRealWedge k))

@[simp] theorem exteriorComplexificationCanonical_tmul (k : ℕ) (z : ℂ) (x : ⋀[ℝ]^k M) :
    exteriorComplexificationCanonical k (z ⊗ₜ[ℝ] x) = z • complexifiedRealWedge k x := by
  simp [exteriorComplexificationCanonical,
    LinearMap.toSpanSingleton_apply]

/-- The basis comparison coincides with the map from the actual universal
alternating property. This establishes canonicity rather than just coordinates. -/
theorem exteriorComplexificationBasisEquiv_eq_canonical (b : Module.Basis I ℝ M) (k : ℕ) :
    (exteriorComplexificationBasisEquiv b k).toLinearMap =
      exteriorComplexificationCanonical (M := M) k := by
  apply ((b.exteriorPower k).baseChange ℂ).ext
  intro s
  rw [Module.Basis.baseChange_apply, LinearEquiv.coe_coe,
    exteriorComplexificationBasisEquiv_basis, exteriorComplexificationCanonical_tmul, one_smul]
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    complexifiedRealWedge_ιMulti, Function.comp_def, Module.Basis.baseChange_apply]

/-- Arbitrary real vectors satisfy the genuine alternating generator formula. -/
theorem exteriorComplexificationBasisEquiv_ιMulti (b : Module.Basis I ℝ M) (k : ℕ)
    (z : ℂ) (v : Fin k → M) :
    exteriorComplexificationBasisEquiv b k (z ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ k v) =
      z • exteriorPower.ιMulti ℂ k (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) := by
  change (exteriorComplexificationBasisEquiv b k).toLinearMap _ = _
  rw [exteriorComplexificationBasisEquiv_eq_canonical,
    exteriorComplexificationCanonical_tmul, complexifiedRealWedge_ιMulti]
end CodexAIGC.MixedHodge