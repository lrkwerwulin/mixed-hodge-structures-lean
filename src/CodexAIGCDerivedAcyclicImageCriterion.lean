import Mathlib.Algebra.Homology.QuasiIso
import CodexAIGCExactInjectiveResolutionTransport

/-! Actual: an exact injective-preserving functor G has
F-acyclic image objects when the actual composite G followed by F is exact.
This criterion will be instantiated with actual product-skyscraper functors,
not with a presupposed Godement acyclicity field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AcyclicResolution
open CategoryTheory CategoryTheory.Limits
universe u v w
variable {A : Type u} {B : Type v} {D : Type w}
  [Category A] [Category B] [Category D] [Abelian A] [Abelian B] [Abelian D]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
variable (G : A ⥤ B) [G.Additive] [G.PreservesHomology] [G.PreservesInjectiveObjects]
variable (F : B ⥤ D) [F.Additive] [(G ⋙ F).PreservesHomology]

theorem higherDerived_image_zero (a : A) (n : ℕ) :
    IsZero ((F.rightDerived (n+1)).obj (G.obj a)) := by
  let I := injectiveResolution a
  let J := mappedInjectiveResolution G I
  apply IsZero.of_iso _ (J.isoRightDerivedObj F (n+1))
  change IsZero ((((G ⋙ F).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology (n+1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]

  let f := ((G ⋙ F).mapHomologicalComplex (.up ℕ)).map I.ι
  have hs : (((G ⋙ F).mapHomologicalComplex (.up ℕ)).obj
      ((CochainComplex.single₀ A).obj a)).ExactAt (n+1) :=
    ShortComplex.exact_of_isZero_X₂ _
      ((G ⋙ F).map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 a (n+1) (by omega)))
  rw [← quasiIsoAt_iff_exactAt f (n+1) hs]
  infer_instance

end CodexAIGC.MixedHodge.AcyclicResolution

