import CodexAIGCCoefficientSheafificationStalkComplexIso
import Mathlib.Algebra.Homology.Additive

/-! Actual constant-presheaf augmentation becomes a quasi-isomorphism on
all stalks, and hence after genuine sheafification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeGodement
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

lemma continuousConstantPresheafAugmentation_stalk_quasiIso
    (hLC : LocallyContractibleSpace M) (x : M) :
    QuasiIso (((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).mapHomologicalComplex (.up ℕ)).map (continuousConstantPresheafCochainAugmentation R M)) := by
  let F := TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x
  let A := continuousConstantCoefficientPresheaf R (M := M)
  let e := (singleMapHomologicalComplex F (.up ℕ) 0).app A
  let f := (F.mapHomologicalComplex (.up ℕ)).map
    (continuousConstantPresheafCochainAugmentation R M)
  have hs : e.inv ≫ f = continuousConstantStalkAugmentation R x := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    change e.inv.f 0 ≫ f.f 0 = continuousConstantStalkMap R x
    simp only [e, f,
      Functor.mapHomologicalComplex_map_f, continuousConstantPresheafCochainAugmentation,
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    rfl
  haveI : QuasiIso (e.inv ≫ f) := hs.symm ▸
    continuousConstantStalkAugmentation_quasiIso R hLC x
  exact quasiIso_of_comp_left e.inv f

abbrev continuousSheafifiedPresheafAugmentation :=
  ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat R)).mapHomologicalComplex (.up ℕ)).map
      (continuousConstantPresheafCochainAugmentation R M)

lemma continuousSheafifiedPresheafAugmentation_stalk_quasiIso
    (hLC : LocallyContractibleSpace M) (x : M) :
    QuasiIso (((godementStalkFunctor R (TopCat.of M) x).mapHomologicalComplex
      (.up ℕ)).map (continuousSheafifiedPresheafAugmentation R (M := M))) := by
  let C := (CochainComplex.single₀ (TopCat.Presheaf (ModuleCat R) (TopCat.of M))).obj
    (continuousConstantCoefficientPresheaf R (M := M))
  let D := continuousCochainPresheafComplex R M
  let f := continuousConstantPresheafCochainAugmentation R M
  let F := godementStalkFunctor R (TopCat.of M) x
  let g := (F.mapHomologicalComplex (.up ℕ)).map
    (continuousSheafifiedPresheafAugmentation R (M := M))
  have hcomp : QuasiIso (coefficientSheafificationStalkUnitMap R x C ≫ g) := by
    letI := continuousConstantPresheafAugmentation_stalk_quasiIso R hLC x
    have hraw : QuasiIso
      (((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).mapHomologicalComplex (.up ℕ)).map f ≫
          coefficientSheafificationStalkUnitMap R x D) := inferInstance
    exact coefficientSheafificationStalkUnitMap_naturality R x f ▸ hraw
  letI := hcomp
  exact quasiIso_of_comp_left (coefficientSheafificationStalkUnitMap R x C) g

lemma continuousSheafifiedPresheafAugmentation_quasiIso
    (hLC : LocallyContractibleSpace M) :
    QuasiIso (continuousSheafifiedPresheafAugmentation R (M := M)) := by
  constructor
  intro n
  rw [quasiIsoAt_iff]
  apply stalks_reflect_shortComplex_quasiIso R (TopCat.of M)
  intro x
  letI := continuousSheafifiedPresheafAugmentation_stalk_quasiIso R hLC x
  have h : QuasiIsoAt
    (((godementStalkFunctor R (TopCat.of M) x).mapHomologicalComplex (.up ℕ)).map
      (continuousSheafifiedPresheafAugmentation R (M := M))) n := inferInstance
  exact (quasiIsoAt_iff _ n).mp h

end CodexAIGC.MixedHodge.ContinuousSingular


