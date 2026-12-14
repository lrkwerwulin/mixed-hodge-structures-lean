import CodexAIGCSmoothModuleGodementShortExact
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.Single

/-! A fixed module sheaf has an actual iterated-cokernel Godement complex.
Its differential is the quotient projection followed by the next genuine
germ unit. Square-zero and augmentation compatibility are the actual
cokernel conditions, with no resolution exactness assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def smoothModuleGodementIter
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    ℕ → SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)
  | 0 => A
  | n+1 => smoothModuleGodementQuotient I (smoothModuleGodementIter A n)

def smoothModuleGodementTerm
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :=
  variableGodementSheaf (smoothFunctionRingSheaf (M := M) I)
    (smoothModuleGodementIter I A n)

def smoothModuleGodementDifferential
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    smoothModuleGodementTerm I A n ⟶ smoothModuleGodementTerm I A (n+1) :=
  smoothModuleGodementQuotientProjection I (smoothModuleGodementIter I A n) ≫
    variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I)
      (smoothModuleGodementIter I A (n+1))

lemma smoothModuleGodementDifferential_squared
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    smoothModuleGodementDifferential I A n ≫
      smoothModuleGodementDifferential I A (n+1) = 0 := by
  let p := smoothModuleGodementQuotientProjection I (smoothModuleGodementIter I A n)
  let u := variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I)
    (smoothModuleGodementIter I A (n+1))
  let q := smoothModuleGodementQuotientProjection I (smoothModuleGodementIter I A (n+1))
  let v := variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I)
    (smoothModuleGodementIter I A (n+2))
  have hz : u ≫ q = 0 := cokernel.condition u
  change (p ≫ u) ≫ (q ≫ v) = 0
  calc
    _ = p ≫ (u ≫ q) ≫ v := by simp only [Category.assoc]
    _ = 0 := by rw [hz, zero_comp, comp_zero]
def smoothModuleGodementResolution
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    CochainComplex (SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) ℕ :=
  CochainComplex.of (smoothModuleGodementTerm I A)
    (smoothModuleGodementDifferential I A) (smoothModuleGodementDifferential_squared I A)

def smoothModuleGodementResolutionAugmentation
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    (CochainComplex.single₀ _).obj A ⟶ smoothModuleGodementResolution I A :=
  (CochainComplex.fromSingle₀Equiv _ A).symm
    ⟨variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A, by
      simp only [smoothModuleGodementResolution, CochainComplex.of.d]
      change variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A ≫
        (smoothModuleGodementQuotientProjection I A ≫
          variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I)
            (smoothModuleGodementQuotient I A)) = 0
      rw [← Category.assoc]
      exact (congrArg (fun a => a ≫ variableGodementSheafUnit
        (smoothFunctionRingSheaf (M := M) I) (smoothModuleGodementQuotient I A))
        (cokernel.condition (variableGodementSheafUnit
          (smoothFunctionRingSheaf (M := M) I) A))).trans (zero_comp)⟩
end CodexAIGC.MixedHodge.ManifoldDifferentialForms

