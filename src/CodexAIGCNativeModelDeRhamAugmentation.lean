import CodexAIGCNativeKernelAugmentation
import CodexAIGCNativeConstantRealSheafKernel
import CodexAIGCLocalDeRhamSheafPositiveExactness

/-! The actual native constant real sheaf
augments the actual coordinate de Rham sheaf complex quasi-isomorphically.
This does not assert that ordinary global sections compute derived sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
open NativeModuleSheaves
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

abbrev nativeModelConstantRealSheaf :=
  (constantSheaf (Opens.grothendieckTopology E) (ModuleCat.{0} ℝ)).obj
    (ModuleCat.of ℝ (ULift.{0} ℝ))

omit [FiniteDimensional ℝ E] in
lemma nativeModelDeRhamComplex_d (n : ℕ) :
    (deRhamSheafComplex (E := E)).d n (n + 1) = formSheafDifferential (E := E) n := by
  simp [deRhamSheafComplex, CochainComplex.of.d]
def nativeModelDeRhamAugmentation :
    (CochainComplex.single₀ (TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of E))).obj
      (nativeModelConstantRealSheaf (E := E)) ⟶ deRhamSheafComplex (E := E) :=
  nativeKernelAugmentation (deRhamSheafComplex (E := E))
    nativeConstantRealSheafInclusion (by
      simpa only [nativeModelDeRhamComplex_d] using
        nativeConstantRealSheafInclusion_differential (E := E))

lemma nativeModelDeRhamComplex_positive_exact (n : ℕ) :
    (deRhamSheafComplex (E := E)).ExactAt (n + 1) := by
  apply ((deRhamSheafComplex (E := E)).exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp)).mpr
  simpa [HomologicalComplex.sc', shortComplexFunctor', nativeModelDeRhamComplex_d,
    positiveDeRhamSheafShortComplex] using deRhamSheaf_positive_exact (E := E) n

instance nativeModelDeRhamAugmentation_quasiIso :
    QuasiIso (nativeModelDeRhamAugmentation (E := E)) := by
  apply nativeKernelAugmentation_quasiIso
  · simpa only [nativeModelDeRhamComplex_d] using
      nativeConstantRealSheafKernelIsLimit (E := E)
  · exact nativeModelDeRhamComplex_positive_exact

end CodexAIGC.MixedHodge.LocalDifferentialForms
