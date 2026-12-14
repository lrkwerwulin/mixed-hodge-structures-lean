import CodexAIGCManifoldSmoothDifferentialForms
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-! Smooth sections of the actual ambient alternating cotangent bundle form
a dependent local predicate. Its locality is inherited from genuine manifold
smoothness, so its sheaf construction introduces no gluing assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open TopologicalSpace CategoryTheory
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def ambientFormLocalPredicate (n : ℕ) :
    TopCat.LocalPredicate (fun x : TopCat.of M => FormFiber I n x) where
  pred {U} α := ContMDiff I (I.prod 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] ℝ)) ∞
    (fun x : U => Bundle.TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ) (x : M) (α x))
  res := by
    intro U V i α hα
    exact hα.comp (contMDiff_inclusion (CategoryTheory.leOfHom i))
  locality := by
    intro U α hα
    let P := (contDiffWithinAt_localInvariantProp
      (I := I) (I' := I.prod 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] ℝ)) ∞).localPredicate
      M (Bundle.TotalSpace (E [⋀^Fin n]→L[ℝ] ℝ) (FormFiber (M := M) I n))
    apply P.locality
    intro x
    obtain ⟨V,hx,i,hV⟩ := hα x
    exact ⟨V,hx,i,hV⟩

def ambientSmoothFormSheaf (n : ℕ) : TopCat.Sheaf (Type u) (TopCat.of M) :=
  TopCat.subsheafToTypes (ambientFormLocalPredicate I n)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
