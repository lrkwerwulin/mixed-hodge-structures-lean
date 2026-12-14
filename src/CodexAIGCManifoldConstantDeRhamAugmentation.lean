import CodexAIGCManifoldConstantSheafKernelIso
import CodexAIGCManifoldDeRhamSheafPositiveExactness
import CodexAIGCNativeKernelAugmentation

/-! The actual constant real sheaf augments the native manifold de Rham
sheaf complex quasi-isomorphically. No global-section acyclicity is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open NativeModuleSheaves
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
def manifoldConstantSheafKernelIsLimit :
    IsLimit (KernelFork.ofι (manifoldConstantSheafInclusion (M := M) I)
      (manifoldConstantSheafInclusion_differential I)) :=
  KernelFork.IsLimit.ofι _ _
    (fun f hf => kernel.lift _ f hf ≫ (manifoldConstantSheafKernelIso I).inv)
    (by intro S f hf
        simp only [manifoldConstantSheafInclusion, Category.assoc,
          Iso.inv_hom_id_assoc, kernel.lift_ι])
    (by intro S f hf m hm
        apply (cancel_mono (manifoldConstantSheafKernelIso I).hom).mp
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        apply (cancel_mono (kernel.ι (manifoldFormSheafDifferential I 0))).mp
        rw [kernel.lift_ι]
        exact hm)

omit [FiniteDimensional ℝ E] in
lemma manifoldDeRhamSheafComplex_d (n : ℕ) :
    (manifoldDeRhamSheafComplex (M := M) I).d n (n+1) =
      manifoldFormSheafDifferential I n := by
  simp [manifoldDeRhamSheafComplex, CochainComplex.of.d]

def manifoldConstantDeRhamAugmentation :
    (CochainComplex.single₀ (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M))).obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).obj
        (ModuleCat.of ℝ (ULift ℝ))) ⟶ manifoldDeRhamSheafComplex I :=
  nativeKernelAugmentation (manifoldDeRhamSheafComplex I)
    (manifoldConstantSheafInclusion I) (by
      simpa only [manifoldDeRhamSheafComplex_d] using
        manifoldConstantSheafInclusion_differential I)

lemma manifoldDeRhamSheafComplex_positive_exact (n : ℕ) :
    (manifoldDeRhamSheafComplex (M := M) I).ExactAt (n+1) := by
  apply ((manifoldDeRhamSheafComplex I).exactAt_iff' n (n+1) (n+1+1)
    (by simp) (by simp)).mpr
  simpa [HomologicalComplex.sc', shortComplexFunctor', manifoldDeRhamSheafComplex_d,
    manifoldPositiveDeRhamShortComplex] using manifoldDeRhamSheaf_positive_exact I n

instance manifoldConstantDeRhamAugmentation_quasiIso :
    QuasiIso (manifoldConstantDeRhamAugmentation (M := M) I) := by
  apply nativeKernelAugmentation_quasiIso
  · simpa only [manifoldDeRhamSheafComplex_d] using manifoldConstantSheafKernelIsLimit I
  · exact manifoldDeRhamSheafComplex_positive_exact I

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
