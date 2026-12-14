import CodexAIGCSmoothSingularOpenIntegration
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Sites.Abelian

/-! Degreewise genuine sheafification of the open smooth singular complex
and its integration map. No stalk or global quasi-isomorphism is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def openCochainComplexOfFunctor
    (C : (Opens M)ᵒᵖ ⥤ CochainComplex (ModuleCat ℝ) ℕ) :
    CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ where
  X n := C ⋙ HomologicalComplex.eval (ModuleCat ℝ) (.up ℕ) n
  d i j :=
    { app := fun U => (C.obj U).d i j
      naturality := fun U V f => (C.map f).comm i j }
  shape i j hij := by
    apply NatTrans.ext
    funext U
    exact (C.obj U).shape i j hij
  d_comp_d' i j k hij hjk := by
    apply NatTrans.ext
    funext U
    exact (C.obj U).d_comp_d i j k

def openCochainMapOfNatTrans
    {C D : (Opens M)ᵒᵖ ⥤ CochainComplex (ModuleCat ℝ) ℕ} (f : C ⟶ D) :
    openCochainComplexOfFunctor C ⟶ openCochainComplexOfFunctor D where
  f n :=
    { app := fun U => (f.app U).f n
      naturality := fun U V g => congrArg (fun h => h.f n) (f.naturality g) }
  comm' i j hij := by
    apply NatTrans.ext
    funext U
    exact (f.app U).comm i j

def smoothSingularPresheafComplex :=
  openCochainComplexOfFunctor (smoothSingularOpenCochainPresheaf (M := M) I)

def manifoldFormPresheafComplex :=
  openCochainComplexOfFunctor (manifoldOpenDeRhamCochainPresheaf (M := M) I)

def integrationPresheafCochainMap :
    manifoldFormPresheafComplex (M := M) I ⟶ smoothSingularPresheafComplex (M := M) I :=
  openCochainMapOfNatTrans (openIntegrationNatTrans (M := M) I)

def smoothSingularSheafComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M)) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat ℝ)).mapHomologicalComplex (.up ℕ)).obj
      (smoothSingularPresheafComplex (M := M) I)

def sheafifiedManifoldFormComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M)) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat ℝ)).mapHomologicalComplex (.up ℕ)).obj
      (manifoldFormPresheafComplex (M := M) I)

def sheafifiedIntegrationCochainMap :
    sheafifiedManifoldFormComplex (M := M) I ⟶ smoothSingularSheafComplex (M := M) I :=
  ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat ℝ)).mapHomologicalComplex (.up ℕ)).map
      (integrationPresheafCochainMap (M := M) I)

end CodexAIGC.MixedHodge.SmoothSingular
