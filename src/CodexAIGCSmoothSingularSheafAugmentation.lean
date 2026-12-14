import CodexAIGCSmoothSingularIntegrationSheafification
import CodexAIGCManifoldConstantDeRhamAugmentation

/-! Genuine constant-sheaf augmentation into the sheafified smooth singular
complex, via actual integration. No augmentation quasi-isomorphism asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
lemma manifoldFormPresheafComplex_d (n : ℕ) :
    (manifoldFormPresheafComplex (M := M) I).d n (n+1) =
      (manifoldFormSheafDifferential (M := M) I n).hom := by
  apply NatTrans.ext
  funext U
  exact manifoldDeRhamComplex_d (M := (Opposite.unop U : Opens M)) I n

def manifoldFormSheafificationComplexIso :
    manifoldDeRhamSheafComplex (M := M) I ≅ sheafifiedManifoldFormComplex (M := M) I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => sheafificationIso (manifoldDifferentialFormSheaf (M := M) I n))
    (by
      intro i j hij
      change i+1 = j at hij
      subst j
      change (sheafificationIso (manifoldDifferentialFormSheaf I i)).hom ≫
        (presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
          (ModuleCat ℝ)).map ((manifoldFormPresheafComplex I).d i (i+1)) = _
      rw [manifoldFormPresheafComplex_d]
      simpa only [manifoldDeRhamSheafComplex_d, sheafificationNatIso,
        Functor.comp_map, Functor.id_map, NatIso.ofComponents_hom_app,
        sheafToPresheaf, ObjectProperty.ι_map] using
        ((sheafificationNatIso (Opens.grothendieckTopology (TopCat.of M))
          (ModuleCat ℝ)).hom.naturality
            (manifoldFormSheafDifferential (M := M) I i)).symm)

def nativeManifoldIntegrationSheafMap :
    manifoldDeRhamSheafComplex (M := M) I ⟶ smoothSingularSheafComplex (M := M) I :=
  (manifoldFormSheafificationComplexIso I).hom ≫ sheafifiedIntegrationCochainMap I

def manifoldConstantSmoothSingularAugmentation :
    (CochainComplex.single₀ (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M))).obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).obj
        (ModuleCat.of ℝ (ULift ℝ))) ⟶ smoothSingularSheafComplex I :=
  manifoldConstantDeRhamAugmentation I ≫ nativeManifoldIntegrationSheafMap I

end CodexAIGC.MixedHodge.SmoothSingular
