import CodexAIGCManifoldTopOpenFormEquiv
import CodexAIGCManifoldDeRhamDerivedComparison
import CodexAIGCSmoothModuleRealGammaDictionary

/-! Genuine sheaf global sections of the native de Rham complex are
isomorphic as a cochain complex to the actual global smooth-form complex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldFormGlobalSectionsIso (n : ℕ) :
    (NativeModuleSheaves.nativeGlobalSections ℝ (TopCat.of M)).obj
      (manifoldDifferentialFormSheaf (M := M) I n) ≅
        ModuleCat.of ℝ (SmoothForm (M := M) I n) :=
  (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat.{0} ℝ) (isTerminalTop : IsTerminal (⊤ : Opens M))).app
      (manifoldDifferentialFormSheaf (M := M) I n) ≪≫
    (manifoldTopOpenFormEquiv (M := M) I n).toModuleIso

def manifoldDeRhamGlobalSectionsComplexIso :
    ((NativeModuleSheaves.nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex
      (.up ℕ)).obj (manifoldDeRhamSheafComplex (M := M) I) ≅
        manifoldDeRhamComplex (M := M) I :=
  HomologicalComplex.Hom.isoOfComponents (manifoldFormGlobalSectionsIso I)
    (by
      intro i j hij
      obtain rfl : j = i+1 := (show i+1 = j from hij).symm
      let e := Sheaf.ΓNatIsoSheafSections
        (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℝ)
          (isTerminalTop : IsTerminal (⊤ : Opens M))
      let A := manifoldDifferentialFormSheaf (M := M) I i
      let B := manifoldDifferentialFormSheaf (M := M) I (i+1)
      let f := manifoldFormSheafDifferential (M := M) I i
      let p := (manifoldTopOpenFormEquiv (M := M) I i).toModuleIso
      let q := (manifoldTopOpenFormEquiv (M := M) I (i+1)).toModuleIso
      let d := ModuleCat.ofHom (exteriorDerivativeLinear (M := M) I i)
      let t := ModuleCat.ofHom
        (exteriorDerivativeLinear (M := (⊤ : Opens M)) I i)
      have ht : p.hom ≫ d = t ≫ q.hom := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro α
        exact (manifoldTopOpenFormEquiv_exteriorDerivative (M := M) I i α).symm
      simp only [manifoldDeRhamComplex_d, Functor.mapHomologicalComplex_obj_d,
        manifoldDeRhamSheafComplex, CochainComplex.of.d]
      change ((e.app A).hom ≫ p.hom) ≫ d =
        (NativeModuleSheaves.nativeGlobalSections ℝ (TopCat.of M)).map f ≫
          ((e.app B).hom ≫ q.hom)
      calc
        _ = (e.app A).hom ≫ (t ≫ q.hom) :=
          (Category.assoc _ _ _).trans (congrArg (fun a => (e.app A).hom ≫ a) ht)
        _ = _ := by
          exact (Category.assoc _ _ _).symm.trans
            (congrArg (fun a => a ≫ q.hom) (e.hom.naturality f).symm) |>.trans
              (Category.assoc _ _ _))
end CodexAIGC.MixedHodge.ManifoldDifferentialForms


