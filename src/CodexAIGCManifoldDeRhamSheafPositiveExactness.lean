import CodexAIGCManifoldDeRhamSheafComplex
import CodexAIGCManifoldOpenLocalPoincare
import CodexAIGCLocalDeRhamSheafPositiveExactness

/-! Positive-degree exactness of native manifold differential-form sheaves
is derived from constructed chart-ball primitives and the sheaf epi
criterion for the differential-to-kernel map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless]

def manifoldPositiveDeRhamKernelLift (n : ℕ) :
    manifoldDifferentialFormSheaf (M := M) I n ⟶
      kernel (manifoldFormSheafDifferential (M := M) I (n+1)) :=
  kernel.lift (manifoldFormSheafDifferential I (n+1))
    (manifoldFormSheafDifferential I n) (manifoldFormSheafDifferential_squared I n)

instance manifoldPositiveDeRhamKernelLift_isLocallySurjective (n : ℕ) :
    CategoryTheory.Sheaf.IsLocallySurjective (manifoldPositiveDeRhamKernelLift (M := M) I n) where
  imageSieve_mem {U} a := by
    intro x hx
    let d := manifoldFormSheafDifferential (M := M) I (n+1)
    let ι := kernel.ι d
    let α : SmoothForm (M := U) I (n+1) := ι.hom.app (op U) a
    have hclosed : exteriorDerivative I α = 0 := by
      have hm := congrArg (TopCat.Sheaf.forget (ModuleCat ℝ) (TopCat.of M)).map
        (kernel.condition d)
      rw [Functor.map_comp,Functor.map_zero] at hm
      have h := congrArg (fun f => f.app (op U) a) hm
      simp only [TopCat.Presheaf.comp_app,ConcreteCategory.comp_apply] at h
      exact h
    obtain ⟨V,hxV,hVU,β,hβ⟩ := manifoldOpenClosedForm_locally_exact I U x hx n α hclosed
    let iVU : V ⟶ U := homOfLE hVU
    refine ⟨V,iVU,?_,hxV⟩
    change ∃ b : SmoothForm (M := V) I n,
      (manifoldPositiveDeRhamKernelLift (M := M) I n).hom.app (op V) b =
        (kernel d).obj.map iVU.op a
    refine ⟨β,?_⟩
    letI : Mono ι.hom :=
      (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono
        (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ) ι).mp inferInstance
    have hinj := (ModuleCat.mono_iff_injective (ι.hom.app (op V))).mp inferInstance
    apply hinj
    have hm := congrArg (TopCat.Sheaf.forget (ModuleCat ℝ) (TopCat.of M)).map
      (kernel.lift_ι d (manifoldFormSheafDifferential I n)
        (manifoldFormSheafDifferential_squared I n))
    rw [Functor.map_comp] at hm
    have hfac := congrArg (fun f => f.app (op V) β) hm
    simp only [TopCat.Presheaf.comp_app,ConcreteCategory.comp_apply] at hfac
    have hnat := congrArg (fun f => f a) (ι.hom.naturality iVU.op)
    simp only [ConcreteCategory.comp_apply] at hnat
    change ι.hom.app (op V) ((kernel d).obj.map iVU.op a) =
      openFormRestriction I hVU (n+1) α at hnat
    change ι.hom.app (op V) ((manifoldPositiveDeRhamKernelLift (M := M) I n).hom.app (op V) β) = exteriorDerivative I β at hfac
    rw [hfac,hnat]
    exact hβ

instance manifoldPositiveDeRhamKernelLift_epi (n : ℕ) :
    Epi (manifoldPositiveDeRhamKernelLift (M := M) I n) :=
  CategoryTheory.Sheaf.epi_of_isLocallySurjective _

def manifoldPositiveDeRhamShortComplex (n : ℕ) :
    ShortComplex (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M)) :=
  ShortComplex.mk (manifoldFormSheafDifferential (M := M) I n)
    (manifoldFormSheafDifferential I (n+1)) (manifoldFormSheafDifferential_squared I n)

theorem manifoldDeRhamSheaf_positive_exact (n : ℕ) :
    (manifoldPositiveDeRhamShortComplex (M := M) I n).Exact := by
  apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
  change Epi (manifoldPositiveDeRhamKernelLift (M := M) I n)
  infer_instance

end CodexAIGC.MixedHodge.ManifoldDifferentialForms


