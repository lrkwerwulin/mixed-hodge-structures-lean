import CodexAIGCSmoothModuleGodementResolution
import CodexAIGCNativeGodementResolutionComplex

/-! Canonical comparisons of actual iterated module cokernels with native
real Godement iterates. Each successor uses the genuine cokernel comparison;
the degree comparison uses the canonical stalk-product isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def smoothModuleGodementIterRealIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    (n : ℕ) →
      (smoothModuleRealForget (M := M) I).obj (smoothModuleGodementIter I A n) ≅
        (NativeGodement.quotientIterFunctor ℝ (TopCat.of M) n).obj
          ((smoothModuleRealForget (M := M) I).obj A)
  | 0 => Iso.refl _
  | n+1 => smoothModuleGodementNativeQuotientIso I (smoothModuleGodementIter I A n) ≪≫
      (NativeGodement.quotientFunctor ℝ (TopCat.of M)).mapIso
        (smoothModuleGodementIterRealIso A n)

def smoothModuleGodementTermRealIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    (smoothModuleRealForget (M := M) I).obj (smoothModuleGodementTerm I A n) ≅
      (NativeGodement.degreeFunctor ℝ (TopCat.of M) n).obj
        ((smoothModuleRealForget (M := M) I).obj A) :=
  smoothModuleRealGodementIso I (smoothModuleGodementIter I A n) ≪≫
    (NativeGodement.degreeZeroFunctor ℝ (TopCat.of M)).mapIso
      (smoothModuleGodementIterRealIso I A n)

@[reassoc] lemma smoothModuleGodementIterRealIso_projection
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    (smoothModuleRealForget (M := M) I).map
        (smoothModuleGodementQuotientProjection I (smoothModuleGodementIter I A n)) ≫
      (smoothModuleGodementIterRealIso I A (n+1)).hom =
    (smoothModuleGodementTermRealIso I A n).hom ≫
      (NativeGodement.quotientProjection ℝ (TopCat.of M)).app
        ((NativeGodement.quotientIterFunctor ℝ (TopCat.of M) n).obj
          ((smoothModuleRealForget (M := M) I).obj A)) := by
  let B := smoothModuleGodementIter I A n
  let e := smoothModuleGodementIterRealIso I A n
  let q := smoothModuleGodementNativeQuotientIso I B
  let g := smoothModuleRealGodementIso I B
  let Q := NativeGodement.quotientFunctor ℝ (TopCat.of M)
  let G := NativeGodement.degreeZeroFunctor ℝ (TopCat.of M)
  let p := NativeGodement.quotientProjection ℝ (TopCat.of M)
  let f := (smoothModuleRealForget (M := M) I).map
    (smoothModuleGodementQuotientProjection I B)
  change f ≫ (q.hom ≫ Q.map e.hom) = (g.hom ≫ G.map e.hom) ≫ p.app _
  calc
    _ = (f ≫ q.hom) ≫ Q.map e.hom := (Category.assoc _ _ _).symm
    _ = (g.hom ≫ p.app _) ≫ Q.map e.hom :=
      congrArg (fun t => t ≫ Q.map e.hom)
        (smoothModuleGodementNativeQuotientIso_projection I B)
    _ = g.hom ≫ (G.map e.hom ≫ p.app _) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun t => g.hom ≫ t) (p.naturality e.hom).symm)
    _ = _ := (Category.assoc _ _ _).symm
end CodexAIGC.MixedHodge.ManifoldDifferentialForms

