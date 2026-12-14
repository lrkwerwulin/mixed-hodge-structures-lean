import CodexAIGCKahlerComplexPairContraction
import CodexAIGCKahlerComplexTypeLowering
import CodexAIGCKahlerMetricAdjoint

/-! The original actual real Lambda complexifies to the actual polarized pair
contraction, hence lowers both actual Hodge types. Prepared for compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

private theorem field_real_degreeContraction (f : Module.Dual ℝ M) (k : ℕ) :
    FieldExteriorContraction.degreeContraction f k =
      ExteriorCreationContraction.degreeContraction f k := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

private theorem complexified_degree_pair (b : PairedFrame n M) (a : Fin n) (k : ℕ) :
    (FieldExteriorContraction.degreeContraction (complexifiedCovector (b.coord (a,1))) k).comp
      (FieldExteriorContraction.degreeContraction (complexifiedCovector (b.coord (a,0))) (k+1)) =
    (2*Complex.I) •
      (FieldExteriorContraction.degreeContraction ((polarizedFrameBasis b).coord (a,1)) k).comp
        (FieldExteriorContraction.degreeContraction ((polarizedFrameBasis b).coord (a,0)) (k+1)) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply,
    FieldExteriorContraction.degreeContraction_coe, Submodule.coe_smul_of_tower] using
    LinearMap.congr_fun (complexified_pair_contraction b a) (x : ExteriorAlgebra ℂ (Carrier M))

theorem degreePairLowering_complexification (b : PairedFrame n M) (a : Fin n) (k : ℕ) :
    (exteriorComplexificationBasisEquiv b k).toLinearMap.comp
      ((degreePairLowering b a k).baseChange ℂ) =
    ((2*Complex.I) •
      (FieldExteriorContraction.degreeContraction ((polarizedFrameBasis b).coord (a,1)) k).comp
        (FieldExteriorContraction.degreeContraction ((polarizedFrameBasis b).coord (a,0)) (k+1))).comp
      (exteriorComplexificationBasisEquiv b (k+2)).toLinearMap := by
  rw [degreePairLowering, ← field_real_degreeContraction, ← field_real_degreeContraction,
    LinearMap.baseChange_comp, ← LinearMap.comp_assoc,
    exteriorComplexification_contraction_square, LinearMap.comp_assoc,
    exteriorComplexification_contraction_square, ← LinearMap.comp_assoc,
    complexified_degree_pair]

/-- True comparison of the original real Lambda with the polarized complex
pair contraction, on the entire actual homogeneous exterior degree. -/
theorem degreeLefschetzLowering_complexification (b : PairedFrame n M) (k : ℕ) :
    (exteriorComplexificationBasisEquiv b k).toLinearMap.comp
      ((degreeLefschetzLowering b k).baseChange ℂ) =
    (complexKahlerLowering b k).comp (exteriorComplexificationBasisEquiv b (k+2)).toLinearMap := by
  have hsum : ((∑ a : Fin n, degreePairLowering b a k).baseChange ℂ) =
      ∑ a : Fin n, (degreePairLowering b a k).baseChange ℂ :=
    map_sum (LinearMap.baseChangeHom ℝ ℂ _ _) _ _
  apply LinearMap.ext
  intro x
  simp only [degreeLefschetzLowering, hsum, LinearMap.comp_apply, complexKahlerLowering,
    LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact LinearMap.congr_fun (degreePairLowering_complexification b a k) x

variable [FiniteDimensional ℝ M]

/-- The original actual real Lambda, after genuine scalar extension, shifts
actual Hodge bidegree by (-1,-1). -/
theorem real_degreeLefschetzLowering_mem_component (b : PairedFrame n M) (k : ℕ) (p : ℤ)
    {x : Carrier (⋀[ℝ]^(k+2) M)}
    (hx : x ∈ ((framePureHodgeStructure b).toFieldPure.exteriorPower (k+2)).component p
      (((k+2:ℕ):ℤ)-p)) :
    (degreeLefschetzLowering b k).baseChange ℂ x ∈
      ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component (p-1) ((k:ℤ)-(p-1)) := by
  have h := complexKahlerLowering_mem_component b k p (Submodule.mem_map_of_mem hx)
  obtain ⟨z,hz,he⟩ := h
  have hs := LinearMap.congr_fun (degreeLefschetzLowering_complexification b k) x
  have he' : z = (degreeLefschetzLowering b k).baseChange ℂ x :=
    (exteriorComplexificationBasisEquiv b k).injective (he.trans hs.symm)
  rw [← he']
  exact hz

end CodexAIGC.MixedHodge.KahlerCovectorOperators