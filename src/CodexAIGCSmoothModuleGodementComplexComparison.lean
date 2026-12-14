import CodexAIGCSmoothModuleGodementIterComparison

/-! The canonical degree comparisons intertwine the actual Godement
differentials, giving an isomorphism of real sheaf cochain complexes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

@[reassoc] lemma smoothModuleGodementIterRealIso_unit
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    (smoothModuleRealForget (M := M) I).map
        (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I)
          (smoothModuleGodementIter I A n)) ≫
      (smoothModuleGodementTermRealIso I A n).hom =
    (smoothModuleGodementIterRealIso I A n).hom ≫
      (NativeGodement.augmentation ℝ (TopCat.of M)).app
        ((NativeGodement.quotientIterFunctor ℝ (TopCat.of M) n).obj
          ((smoothModuleRealForget (M := M) I).obj A)) := by
  let B := smoothModuleGodementIter I A n
  let e := smoothModuleGodementIterRealIso I A n
  let g := smoothModuleRealGodementIso I B
  let G := NativeGodement.degreeZeroFunctor ℝ (TopCat.of M)
  let u := NativeGodement.augmentation ℝ (TopCat.of M)
  let f := (smoothModuleRealForget (M := M) I).map
    (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) B)
  change f ≫ (g.hom ≫ G.map e.hom) = e.hom ≫ u.app _
  calc
    _ = (f ≫ g.hom) ≫ G.map e.hom := (Category.assoc _ _ _).symm
    _ = u.app _ ≫ G.map e.hom := congrArg (fun t => t ≫ G.map e.hom)
      (smoothModuleRealGodementComparison_unit I B)
    _ = _ := (u.naturality e.hom).symm
lemma smoothModuleGodementTermRealIso_differential
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    (smoothModuleRealForget (M := M) I).map (smoothModuleGodementDifferential I A n) ≫
      (smoothModuleGodementTermRealIso I A (n+1)).hom =
    (smoothModuleGodementTermRealIso I A n).hom ≫
      (NativeGodement.differential ℝ (TopCat.of M) n).app
        ((smoothModuleRealForget (M := M) I).obj A) := by
  rw [smoothModuleGodementDifferential, Functor.map_comp, Category.assoc,
    smoothModuleGodementIterRealIso_unit, ← Category.assoc,
    smoothModuleGodementIterRealIso_projection, Category.assoc]
  rfl

def smoothModuleGodementRealComplexIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    ((smoothModuleRealForget (M := M) I).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (smoothModuleGodementResolution I A) ≅
      (NativeGodement.resolutionFunctor ℝ (TopCat.of M)).obj
        ((smoothModuleRealForget (M := M) I).obj A) :=
  HomologicalComplex.Hom.isoOfComponents (smoothModuleGodementTermRealIso I A)
    (by
      intro i j hij
      obtain rfl : j = i+1 := (show i+1 = j from hij).symm
      simpa [smoothModuleGodementResolution, CochainComplex.of.d,
        NativeGodement.resolutionFunctor_d] using
        (smoothModuleGodementTermRealIso_differential I A i).symm)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms

