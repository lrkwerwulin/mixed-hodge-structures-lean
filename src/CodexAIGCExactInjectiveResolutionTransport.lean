import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! Actual: an exact functor preserving injectives carries
an actual injective resolution to an actual injective resolution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AcyclicResolution
open CategoryTheory CategoryTheory.Limits
universe u v
variable {A : Type u} {B : Type v} [Category A] [Category B] [Abelian A] [Abelian B]
variable (G : A ⥤ B) [G.Additive] [G.PreservesHomology] [G.PreservesInjectiveObjects]

def mappedInjectiveResolution {a : A} (I : InjectiveResolution a) :
    InjectiveResolution (G.obj a) where
  cocomplex := (G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  injective n := by
    change Injective (G.obj (I.cocomplex.X n))
    exact G.injective_obj_of_injective (I.injective n)
  ι := ((HomologicalComplex.singleMapHomologicalComplex G (.up ℕ) 0).app a).inv ≫
    (G.mapHomologicalComplex (.up ℕ)).map I.ι
  quasiIso := by infer_instance

end CodexAIGC.MixedHodge.AcyclicResolution

