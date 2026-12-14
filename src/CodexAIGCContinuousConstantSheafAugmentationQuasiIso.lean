import CodexAIGCContinuousSheafifiedAugmentationQuasiIso

/-! The actual constant sheaf is resolved by sheafified continuous singular
cochains on every classically locally contractible space. This is a local
resolution statement; no assertion of global-section acyclicity is made. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

lemma continuousConstantSheafAugmentation_comparison :
    let F := presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat R)
    let A := continuousConstantCoefficientPresheaf R (M := M)
    ((singleMapHomologicalComplex F (.up ℕ) 0).app A).inv ≫
      continuousSheafifiedPresheafAugmentation R (M := M) =
        continuousConstantSheafAugmentation R M := by
  dsimp only
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change (((singleMapHomologicalComplex
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat R))
    (.up ℕ) 0).app (continuousConstantCoefficientPresheaf R (M := M))).inv).f 0 ≫
      (continuousSheafifiedPresheafAugmentation R (M := M)).f 0 =
        continuousConstantSheafAugmentationZero R M
  simp only [
    continuousSheafifiedPresheafAugmentation, Functor.mapHomologicalComplex_map_f,
    continuousConstantPresheafCochainAugmentation,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  rfl

lemma continuousConstantSheafAugmentation_quasiIso (hLC : LocallyContractibleSpace M) :
    QuasiIso (continuousConstantSheafAugmentation R M) := by
  let F := presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat R)
  let A := continuousConstantCoefficientPresheaf R (M := M)
  let e := (singleMapHomologicalComplex F (.up ℕ) 0).app A
  letI := continuousSheafifiedPresheafAugmentation_quasiIso R hLC
  have h : QuasiIso (e.inv ≫ continuousSheafifiedPresheafAugmentation R (M := M)) :=
    inferInstance
  exact continuousConstantSheafAugmentation_comparison R (M := M) ▸ h

end CodexAIGC.MixedHodge.ContinuousSingular

