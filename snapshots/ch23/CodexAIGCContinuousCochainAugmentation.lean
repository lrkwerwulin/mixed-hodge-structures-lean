import CodexAIGCContinuousCochainDegreePresheaf
import Mathlib.Algebra.Homology.SingleHomology

/-! Actual constant coefficient cochains and their native augmentation.
The zeroth cochain assigns r to every actual zero simplex. Its coboundary
vanishes by the two signed faces, not by an assumed augmentation condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial BigOperators
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R]

 def continuousChainAugmentation (X : TopCat.{0}) :
    ((continuousChainFunctor R).obj X).X 0 ⟶ ModuleCat.of R R :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) 0).desc
    (Cofan.mk _ (fun _ => 𝟙 _))

lemma continuousChainAugmentation_generator (X : TopCat.{0})
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk 0))) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ continuousChainAugmentation R X = 𝟙 _ :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) 0).fac
    (Cofan.mk _ (fun _ => 𝟙 _)) ⟨σ⟩

lemma continuousChainAugmentation_boundary (X : TopCat.{0}) :
    ((continuousChainFunctor R).obj X).d 1 0 ≫ continuousChainAugmentation R X = 0 := by
  change (SSet.chainComplex (TopCat.toSSet.obj X) (ModuleCat.of R R)).d 1 0 ≫ _ = _
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [←Category.assoc,SSet.ιChainComplex_d]
  simp [continuousChainAugmentation_generator,
    Fin.sum_univ_two]

lemma continuousChainAugmentation_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    ((continuousChainFunctor R).map f).f 0 ≫ continuousChainAugmentation R Y =
      continuousChainAugmentation R X := by
  change (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)).f 0 ≫ _ = _
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [←Category.assoc,SSet.ι_chainComplexMap_f,
    continuousChainAugmentation_generator,continuousChainAugmentation_generator]

 def continuousConstantZeroCochain (X : TopCat.{0}) :
    R →ₗ[R] (((continuousCochainFunctor R).obj (op X)).X 0) where
  toFun r := r • (continuousChainAugmentation R X).hom
  map_add' a b := add_smul a b _
  map_smul' a b := (smul_smul a b _).symm

lemma continuousConstantZeroCochain_closed (X : TopCat.{0}) (r : R) :
    (((continuousCochainFunctor R).obj (op X)).d 0 1)
      (continuousConstantZeroCochain R X r) = 0 := by
  apply LinearMap.ext
  intro x
  have h := ConcreteCategory.congr_hom (continuousChainAugmentation_boundary R X) x
  change (r • (continuousChainAugmentation R X).hom)
    ((((continuousChainFunctor R).obj X).d 1 0) x) = (0 : R)
  rw [LinearMap.smul_apply]
  change (continuousChainAugmentation R X)
    ((((continuousChainFunctor R).obj X).d 1 0) x) = 0 at h
  rw [h,smul_zero]

 def continuousConstantPresheafAugmentation {M : Type} [TopologicalSpace M] :
    (Functor.const (Opens M)ᵒᵖ).obj (ModuleCat.of R R) ⟶
      continuousCochainDegreePresheaf R (M := M) 0 where
  app U := ModuleCat.ofHom (continuousConstantZeroCochain R (TopCat.of (unop U : Opens M)))
  naturality U V f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change R at r
    apply LinearMap.ext
    intro x
    have h := ConcreteCategory.congr_hom
      (continuousChainAugmentation_naturality R
        (TopCat.ofHom (ContinuousMap.inclusion (leOfHom f.unop)))) x
    change r • (continuousChainAugmentation R (TopCat.of (unop V : Opens M))) x =
      r • (continuousChainAugmentation R (TopCat.of (unop U : Opens M)))
        ((((continuousChainFunctor R).map
          (TopCat.ofHom (ContinuousMap.inclusion (leOfHom f.unop)))).f 0) x)
    exact congrArg (fun z => r • z) h.symm

lemma continuousConstantPresheafAugmentation_closed {M : Type} [TopologicalSpace M] :
    continuousConstantPresheafAugmentation R (M := M) ≫
      continuousCochainPresheafDifferential R 0 = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact continuousConstantZeroCochain_closed R _ r
end CodexAIGC.MixedHodge.ContinuousSingular
