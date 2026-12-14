import CodexAIGCSl2HomogeneousGroupDifferentials
import CodexAIGCSl2PolynomialMultiplicityGroupAction
import CodexAIGCLinearCurveDerivativeSpan
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Actual unipotent derivatives of the genuine group representation on a
finite-dimensional Lie module. Polynomial tensor generators span the original
space; their derivatives are transported by actual continuous linear maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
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

def polynomialMultiplicityGenerators : Set V :=
  {x | ∃ (m : ℕ) (p : PolynomialModel.Homogeneous m)
    (v : TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)),
    x = polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)}

theorem polynomialMultiplicityMap_mem_generator_span (m : ℕ)
    (z : polynomialMultiplicity (V := V) m) :
    polynomialMultiplicityMap (V := V) m z ∈
      Submodule.span ℝ (polynomialMultiplicityGenerators (V := V)) := by
  induction z using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using
      (Submodule.zero_mem (Submodule.span ℝ (polynomialMultiplicityGenerators (V := V))))
  | tmul p v => exact Submodule.subset_span ⟨m, p, v, rfl⟩
  | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy

theorem polynomialMultiplicityGenerators_span :
    Submodule.span ℝ (polynomialMultiplicityGenerators (V := V)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨z, rfl⟩ := (bookPolynomialMultiplicityDecompositionEquiv (V := V)).surjective x
  induction z using DirectSum.induction_on with
  | zero => simpa only [map_zero] using
      (Submodule.zero_mem (Submodule.span ℝ (polynomialMultiplicityGenerators (V := V))))
  | of m z => exact polynomialMultiplicityMap_mem_generator_span m z
  | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ (hx trivial) (hy trivial)

theorem bookPolynomialGroup_lower_hasDerivAt_generator (m : ℕ)
    (p : PolynomialModel.Homogeneous m)
    (v : TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)) :
    HasDerivAt (fun t : ℝ => bookPolynomialGroupRepresentation (V := V)
      (PolynomialModel.lowerUnipotent t) (polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)))
      (⁅ell, polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)⁆) 0 := by
  let f : PolynomialModel.Homogeneous m →ₗ[ℝ] V :=
    (polynomialMultiplicityMap (V := V) m).comp
      ((TensorProduct.mk ℝ (PolynomialModel.Homogeneous m)
        (TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m))).flip v)
  let fc : PolynomialModel.Homogeneous m →L[ℝ] V := f.toContinuousLinearMap
  have h := fc.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (PolynomialModel.homogeneousGroup_lower_hasDerivAt m p)
  convert h using 1
  · ext t
    exact bookPolynomialGroupRepresentation_multiplicity (V := V)
      (PolynomialModel.lowerUnipotent t) m p v
  · change ⁅ell, polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)⁆ =
      polynomialMultiplicityMap (V := V) m (PolynomialModel.raisingPolynomial m p ⊗ₜ[ℝ] v)
    rw [← PolynomialModel.homogeneous_ell]
    exact (polynomialMultiplicityMap_lie_tmul m ell p v).symm

theorem bookPolynomialGroup_upper_hasDerivAt_generator (m : ℕ)
    (p : PolynomialModel.Homogeneous m)
    (v : TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)) :
    HasDerivAt (fun t : ℝ => bookPolynomialGroupRepresentation (V := V)
      (PolynomialModel.upperUnipotent t) (polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)))
      (⁅lambda, polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)⁆) 0 := by
  let f : PolynomialModel.Homogeneous m →ₗ[ℝ] V :=
    (polynomialMultiplicityMap (V := V) m).comp
      ((TensorProduct.mk ℝ (PolynomialModel.Homogeneous m)
        (TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m))).flip v)
  let fc : PolynomialModel.Homogeneous m →L[ℝ] V := f.toContinuousLinearMap
  have h := fc.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (PolynomialModel.homogeneousGroup_upper_hasDerivAt m p)
  convert h using 1
  · ext t
    exact bookPolynomialGroupRepresentation_multiplicity (V := V)
      (PolynomialModel.upperUnipotent t) m p v
  · change ⁅lambda, polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)⁆ =
      polynomialMultiplicityMap (V := V) m (PolynomialModel.loweringPolynomial m p ⊗ₜ[ℝ] v)
    rw [← PolynomialModel.homogeneous_lambda]
    exact (polynomialMultiplicityMap_lie_tmul m lambda p v).symm

theorem bookPolynomialGroup_lower_hasDerivAt (x : V) :
    HasDerivAt (fun t : ℝ => bookPolynomialGroupRepresentation (V := V)
      (PolynomialModel.lowerUnipotent t) x) (⁅ell, x⁆) 0 := by
  apply linearCurve_hasDerivAt_of_span
    (fun t => bookPolynomialGroupRepresentation (V := V) (PolynomialModel.lowerUnipotent t))
    (LieModule.toEnd ℝ RealSl2 V ell) (polynomialMultiplicityGenerators (V := V))
    polynomialMultiplicityGenerators_span
  rintro _ ⟨m, p, v, rfl⟩
  exact bookPolynomialGroup_lower_hasDerivAt_generator m p v

theorem bookPolynomialGroup_upper_hasDerivAt (x : V) :
    HasDerivAt (fun t : ℝ => bookPolynomialGroupRepresentation (V := V)
      (PolynomialModel.upperUnipotent t) x) (⁅lambda, x⁆) 0 := by
  apply linearCurve_hasDerivAt_of_span
    (fun t => bookPolynomialGroupRepresentation (V := V) (PolynomialModel.upperUnipotent t))
    (LieModule.toEnd ℝ RealSl2 V lambda) (polynomialMultiplicityGenerators (V := V))
    polynomialMultiplicityGenerators_span
  rintro _ ⟨m, p, v, rfl⟩
  exact bookPolynomialGroup_upper_hasDerivAt_generator m p v

end CodexAIGC.MixedHodge.Sl2Lefschetz
