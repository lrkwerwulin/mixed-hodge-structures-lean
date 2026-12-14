import CodexAIGCRealModuleSheafification
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Topology.Sheaves.Limits
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Sites.Limits
import CodexAIGCLocalPoincareNeighborhood
import CodexAIGCLocalDeRhamSheafComplex
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-! Native categorical positive-degree de Rham exactness.
Actual local ball primitives make the differential-to-kernel locally surjective;
the sheaf epi theorem and native kernel-lift criterion then give Exact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [hfd : FiniteDimensional ℝ E]

/-- The canonical actual differential lifted to the next native kernel. -/
def positiveDeRhamKernelLift (n : ℕ) :
    differentialFormSheaf (E := E) n ⟶ kernel (formSheafDifferential (E := E) (n + 1)) :=
  kernel.lift (formSheafDifferential (E := E) (n + 1))
    (formSheafDifferential (E := E) n) (formSheafDifferential_squared n)

instance positiveDeRhamKernelLift_isLocallySurjective (n : ℕ) :
    CategoryTheory.Sheaf.IsLocallySurjective (positiveDeRhamKernelLift (E := E) n) where
  imageSieve_mem {U} a := by
    intro x hx
    let d := formSheafDifferential (E := E) (n + 1)
    let ι := kernel.ι d
    let α : FormOn E U (n + 1) := ι.hom.app (op U) a
    have hclosed : exteriorDerivativeOn U.isOpen.uniqueDiffOn (n + 1) α = 0 := by
      have hm := congrArg (TopCat.Sheaf.forget (ModuleCat ℝ) (TopCat.of E)).map (kernel.condition d)
      rw [Functor.map_comp, Functor.map_zero] at hm
      have h := congrArg (fun f => f.app (op U) a) hm
      simp only [TopCat.Presheaf.comp_app, ConcreteCategory.comp_apply] at h
      change (deRhamComplexOn U.isOpen).d (n + 1) (n + 1 + 1) α = 0 at h
      simp only [deRhamComplexOn_d, deRhamComplexOn_X] at h
      with_reducible_and_instances exact h
    obtain ⟨V, hxV, iVU, β, hβ⟩ := closedForm_locally_exact U x hx n α hclosed
    refine ⟨V, iVU, ?_, hxV⟩
    change ∃ b : FormOn E V n,
      (positiveDeRhamKernelLift (E := E) n).hom.app (op V) b =
        (kernel d).obj.map iVU.op a
    refine ⟨β, ?_⟩
    letI : Mono ι.hom :=
      (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono (Opens.grothendieckTopology (TopCat.of E)) (ModuleCat ℝ) ι).mp inferInstance
    have hinj := (ModuleCat.mono_iff_injective (ι.hom.app (op V))).mp inferInstance
    apply hinj
    have hm := congrArg (TopCat.Sheaf.forget (ModuleCat ℝ) (TopCat.of E)).map
      (kernel.lift_ι d (formSheafDifferential (E := E) n) (formSheafDifferential_squared n))
    rw [Functor.map_comp] at hm
    have hfac := congrArg (fun f => f.app (op V) β) hm
    simp only [TopCat.Presheaf.comp_app, ConcreteCategory.comp_apply] at hfac
    change ι.hom.app (op V) ((positiveDeRhamKernelLift (E := E) n).hom.app (op V) β) =
      (deRhamComplexOn V.isOpen).d n (n + 1) β at hfac
    simp only [deRhamComplexOn_d] at hfac
    have hnat := congrArg (fun f => f a) (ι.hom.naturality iVU.op)
    simp only [ConcreteCategory.comp_apply] at hnat
    change ι.hom.app (op V) ((kernel d).obj.map iVU.op a) =
      (deRhamDegreePresheaf (E := E) (n + 1)).map iVU.op α at hnat
    rw [deRhamDegreePresheaf_map_apply] at hnat
    rw [hfac, hnat]
    exact hβ

instance positiveDeRhamKernelLift_epi (n : ℕ) :
    Epi (positiveDeRhamKernelLift (E := E) n) :=
  CategoryTheory.Sheaf.epi_of_isLocallySurjective _

def positiveDeRhamSheafShortComplex (n : ℕ) :
    ShortComplex (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of E)) :=
  ShortComplex.mk (formSheafDifferential (E := E) n)
    (formSheafDifferential (E := E) (n + 1)) (formSheafDifferential_squared n)

include hfd in
/-- Genuine exactness in the native category of real-module sheaves. -/
theorem deRhamSheaf_positive_exact (n : ℕ) :
    (positiveDeRhamSheafShortComplex (E := E) n).Exact := by
  apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
  change Epi (positiveDeRhamKernelLift (E := E) n)
  infer_instance

end CodexAIGC.MixedHodge.LocalDifferentialForms















