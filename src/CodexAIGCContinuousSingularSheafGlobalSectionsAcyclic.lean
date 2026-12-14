import CodexAIGCContinuousSingularSheafFlasque
import CodexAIGCNativeFlasqueGodementAcyclic
import CodexAIGCNativeCycleGlobalSectionsAcyclic

/-! Actual Gamma acyclicity of continuous singular sheaf terms over real
coefficients on metrizable spaces follows from their proved flasqueness.
Integer extension includes genuine zero terms below zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeModuleSheaves
variable {M : Type} [TopologicalSpace M]

def nativeContinuousSingularSheafBoundedComplex :
    CochainComplex.Plus (ModuleSheaf ℝ (TopCat.of M)) :=
  ⟨(continuousCochainSheafComplex ℝ M).extend ComplexShape.embeddingUpNat,
    ⟨0, inferInstance⟩⟩

variable [MetrizableSpace M]

theorem continuousSingularSheafTerm_globalSectionsAcyclic (n : ℕ) :
    NativeGlobalSectionsAcyclic ℝ (TopCat.of M)
      ((continuousCochainSheafComplex ℝ M).X n) := by
  letI : TopCat.Sheaf.IsFlasque ((continuousCochainSheafComplex ℝ M).X n) :=
    metrizableContinuousSingularSheaf_isFlasque n
  exact nativeFlasqueSheaf_globalSectionsAcyclic _

theorem nativeContinuousSingularSheafTerm_globalSectionsAcyclic (i : ℤ) :
    NativeGlobalSectionsAcyclic ℝ (TopCat.of M)
      ((nativeContinuousSingularSheafBoundedComplex (M := M)).obj.X i) := by
  let K := continuousCochainSheafComplex ℝ M
  by_cases hi : 0 ≤ i
  · have he : ComplexShape.embeddingUpNat.f (Int.toNat i) = i := by
      simpa using Int.toNat_of_nonneg hi
    apply nativeGlobalSectionsAcyclic_of_iso ℝ (TopCat.of M)
      (K.extendXIso ComplexShape.embeddingUpNat he).symm
    exact continuousSingularSheafTerm_globalSectionsAcyclic (Int.toNat i)
  · apply nativeGlobalSectionsAcyclic_of_isZero
    exact K.isZero_extend_X ComplexShape.embeddingUpNat i (by
      intro j hj
      change (j : ℤ) = i at hj
      omega)

end CodexAIGC.MixedHodge.ContinuousSingular
