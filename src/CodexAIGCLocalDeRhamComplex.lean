import CodexAIGCLocalFormPullback
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex

/-! The actual nonnegative de Rham complex of an open coordinate domain,
with pullback chain maps. Its differential is the representative-independent
exterior derivative, not an abstract differential supplied as input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open CategoryTheory
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance complexDomainHasQuotient
    (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] (U : Set D) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw D U n) (Submodule ℝ (SmoothFormOnRaw D U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw D U n)

def deRhamComplexOn {U : Set E} (hU : IsOpen U) : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of
    (fun n => ModuleCat.of ℝ (FormOn E U n))
    (fun n => ModuleCat.ofHom (exteriorDerivativeOn hU.uniqueDiffOn n)) (by
      intro n
      apply ModuleCat.hom_ext
      exact exteriorDerivativeOn_comp hU n)

@[simp] theorem deRhamComplexOn_X {U : Set E} (hU : IsOpen U) (n : ℕ) :
    (deRhamComplexOn hU).X n = ModuleCat.of ℝ (FormOn E U n) := rfl

@[simp] theorem deRhamComplexOn_d {U : Set E} (hU : IsOpen U) (n : ℕ) :
    (deRhamComplexOn hU).d n (n+1) =
      ModuleCat.ofHom (exteriorDerivativeOn hU.uniqueDiffOn n) := by
  simp [deRhamComplexOn, CochainComplex.of.d]

def deRhamPullback {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f U) (hUV : Set.MapsTo f U V) :
    deRhamComplexOn hV ⟶ deRhamComplexOn hU :=
  CochainComplex.ofHom
    (fun n => ModuleCat.ofHom (pullbackOn hU.uniqueDiffOn f hf hUV n)) (by
      intro n
      simp only [deRhamComplexOn_d]
      apply ModuleCat.hom_ext
      exact exteriorDerivativeOn_comp_pullbackOn hU hV.uniqueDiffOn f hf hUV n)

@[simp] theorem deRhamPullback_f {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f U) (hUV : Set.MapsTo f U V) (n : ℕ) :
    (deRhamPullback hU hV f hf hUV).f n =
      ModuleCat.ofHom (pullbackOn hU.uniqueDiffOn f hf hUV n) := rfl

end CodexAIGC.MixedHodge.LocalDifferentialForms
