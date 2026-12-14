import CodexAIGCManifoldOpenDifferentialFormSheaf
import Mathlib.Geometry.Manifold.Sheaf.Smooth

/-! Smooth functions act pointwise on genuine smooth alternating cotangent
sections. Smoothness follows from the vector-bundle scalar multiplication
theorem; no acyclicity or gluing conclusion is an input. -/
noncomputable section
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
-- The upstream smooth-function ring sheaf has a common-universe restriction;
-- the real coefficient ring therefore fixes this wrapper to Type 0.
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

abbrev SmoothFunction := ContMDiffMap I 𝓘(ℝ,ℝ) M ℝ ∞

def smoothFunctionRingSheaf := smoothSheafRing I 𝓘(ℝ,ℝ) M ℝ

def smoothFunctionFormAction (n : ℕ) (f : SmoothFunction (M := M) I)
    (α : SmoothForm (M := M) I n) : SmoothForm (M := M) I n :=
  ⟨fun x => f x • α x, f.contMDiff.smul_section α.contMDiff⟩

@[simp] theorem smoothFunctionFormAction_apply (n : ℕ)
    (f : SmoothFunction (M := M) I) (α : SmoothForm (M := M) I n) (x : M) :
    smoothFunctionFormAction I n f α x = f x • α x := rfl

instance smoothFunctionFormSMul (n : ℕ) :
    SMul (SmoothFunction (M := M) I) (SmoothForm (M := M) I n) :=
  ⟨smoothFunctionFormAction I n⟩

instance smoothFunctionFormModule (n : ℕ) :
    Module (SmoothFunction (M := M) I) (SmoothForm (M := M) I n) where
  one_smul α := smoothForm_ext I fun x => one_smul ℝ (α x)
  mul_smul f g α := smoothForm_ext I fun x => mul_smul (f x) (g x) (α x)
  smul_zero f := smoothForm_ext I fun x => smul_zero (f x)
  smul_add f α β := smoothForm_ext I fun x => smul_add (f x) (α x) (β x)
  add_smul f g α := smoothForm_ext I fun x => add_smul (f x) (g x) (α x)
  zero_smul α := smoothForm_ext I fun x => zero_smul ℝ (α x)

def openSmoothFunctionRestriction {U V : Opens M} (h : U ≤ V)
    (f : SmoothFunction (M := V) I) : SmoothFunction (M := U) I :=
  ⟨fun x => f (Opens.inclusion h x), f.contMDiff.comp (contMDiff_inclusion h)⟩

theorem openFormRestriction_function_smul [I.Boundaryless]
    {U V : Opens M} (h : U ≤ V) (n : ℕ)
    (f : SmoothFunction (M := V) I) (α : SmoothForm (M := V) I n) :
    openFormRestriction I h n (f • α) =
      openSmoothFunctionRestriction I h f • openFormRestriction I h n α := by
  apply smoothForm_ext I
  intro x
  ext v
  rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
