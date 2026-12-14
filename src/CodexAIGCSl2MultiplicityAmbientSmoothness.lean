import Mathlib.Analysis.Matrix.Normed
import CodexAIGCSl2PolynomialMatrixSmoothness
import CodexAIGCSl2MultiplicityGroupDifferentials

/-! A genuine globally smooth matrix extension of the actual group action
on any finite-dimensional real Lie module, using actual polynomial tensor
multiplicities rather than an assumed smoothness field. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
open scoped TensorProduct DirectSum
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]
attribute [local instance] PolynomialModel.homogeneousNormedAddCommGroup
  PolynomialModel.homogeneousNormedSpace

local instance (m : ℕ) : AddCommGroup (polynomialMultiplicity (V := V) m) :=
  inferInstanceAs (AddCommGroup (PolynomialModel.Homogeneous m ⊗[ℝ]
    TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)))
local instance (m : ℕ) : Module ℝ (polynomialMultiplicity (V := V) m) :=
  inferInstanceAs (Module ℝ (PolynomialModel.Homogeneous m ⊗[ℝ]
    TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)))

def polynomialMultiplicityAmbientEnd (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Module.End ℝ (polynomialMultiplicity (V := V) m) :=
  TensorProduct.map (PolynomialModel.homogeneousGroupAmbientExtension m A) LinearMap.id

def bookPolynomialAmbientEnd (A : Matrix (Fin 2) (Fin 2) ℝ) : Module.End ℝ V :=
  (bookPolynomialMultiplicityDecompositionEquiv (V := V)).toLinearMap.comp
    ((DirectSum.lmap (fun m => polynomialMultiplicityAmbientEnd (V := V) m A)).comp
      (bookPolynomialMultiplicityDecompositionEquiv (V := V)).symm.toLinearMap)

theorem bookPolynomialAmbientEnd_multiplicity (A : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (p : PolynomialModel.Homogeneous m)
    (v : TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)) :
    bookPolynomialAmbientEnd (V := V) A
      (polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)) =
      polynomialMultiplicityMap (V := V) m
        ((PolynomialModel.homogeneousGroupAmbientExtension m A p) ⊗ₜ[ℝ] v) := by
  change bookPolynomialMultiplicityDecompositionEquiv (V := V)
      (DirectSum.lmap (fun r => polynomialMultiplicityAmbientEnd (V := V) r A)
        ((bookPolynomialMultiplicityDecompositionEquiv (V := V)).symm
          (bookPolynomialMultiplicityDecompositionEquiv (V := V)
            (DirectSum.lof ℝ ℕ (polynomialMultiplicity (V := V)) m (p ⊗ₜ[ℝ] v))))) = _
  rw [LinearEquiv.symm_apply_apply, DirectSum.lmap_lof]
  change bookPolynomialMultiplicityDecompositionEquiv (V := V)
      (DirectSum.lof ℝ ℕ (polynomialMultiplicity (V := V)) m
        (TensorProduct.map (PolynomialModel.homogeneousGroupAmbientExtension m A)
          LinearMap.id (p ⊗ₜ[ℝ] v))) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

theorem bookPolynomialAmbientEnd_restrict (g : PolynomialModel.RealSl2Group) :
    bookPolynomialAmbientEnd (V := V) (g : Matrix (Fin 2) (Fin 2) ℝ) =
      bookPolynomialGroupRepresentation (V := V) g := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℝ (polynomialMultiplicityGenerators (V := V)) := by
    rw [polynomialMultiplicityGenerators_span]
    trivial
  refine Submodule.span_induction (p := fun x _ =>
    bookPolynomialAmbientEnd (V := V) (g : Matrix (Fin 2) (Fin 2) ℝ) x =
      bookPolynomialGroupRepresentation (V := V) g x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨m, p, v, rfl⟩
    rw [bookPolynomialAmbientEnd_multiplicity, bookPolynomialGroupRepresentation_multiplicity,
      PolynomialModel.homogeneousGroupAmbientExtension_restrict]
  · simp only [map_zero]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro c x _ hx
    simp only [map_smul, hx]


theorem bookPolynomialAmbientEnd_contDiff_generator (m : ℕ)
    (p : PolynomialModel.Homogeneous m)
    (v : TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)) :
    ContDiff ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℝ =>
      bookPolynomialAmbientEnd (V := V) A
        (polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v))) := by
  let f : PolynomialModel.Homogeneous m →ₗ[ℝ] V :=
    (polynomialMultiplicityMap (V := V) m).comp
      ((TensorProduct.mk ℝ (PolynomialModel.Homogeneous m)
        (TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m))).flip v)
  let fc : PolynomialModel.Homogeneous m →L[ℝ] V := f.toContinuousLinearMap
  convert fc.contDiff.comp (PolynomialModel.homogeneousGroupAmbientExtension_contDiff m p) using 1
  ext A
  exact bookPolynomialAmbientEnd_multiplicity A m p v

theorem bookPolynomialAmbientEnd_contDiff (x : V) :
    ContDiff ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℝ => bookPolynomialAmbientEnd (V := V) A x) := by
  apply linearOperator_contDiff_of_span (bookPolynomialAmbientEnd (V := V)) ∞
    (polynomialMultiplicityGenerators (V := V)) polynomialMultiplicityGenerators_span
  rintro _ ⟨m, p, v, rfl⟩
  exact bookPolynomialAmbientEnd_contDiff_generator m p v

theorem bookPolynomialAmbientEnd_operator_contDiff :
    ContDiff ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℝ =>
      Module.End.toContinuousLinearMap (𝕜 := ℝ) V (bookPolynomialAmbientEnd (V := V) A)) := by
  apply contDiff_operator_of_pointwise
  intro x
  exact bookPolynomialAmbientEnd_contDiff x

end CodexAIGC.MixedHodge.Sl2Lefschetz
