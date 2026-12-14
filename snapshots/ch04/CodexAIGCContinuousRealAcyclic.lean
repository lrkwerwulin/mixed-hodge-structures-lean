import CodexAIGCContinuousRealSmoothModule
import CodexAIGCRestrictionAcyclicity
import Mathlib.RingTheory.Flat.TorsionFree

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff

namespace CodexAIGC.ContinuousRealAcyclic

open CategoryTheory Limits TopologicalSpace Opposite
  MixedHodge.ManifoldDifferentialForms MixedHodge.NativeModuleSheaves
  MixedHodge.NativeSheafCoefficients

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [hM : IsManifold I ∞ M]

private def model : ModuleSheaf ℝ (TopCat.of M) :=
  (smoothModuleRealForget (M := M) I).obj (ContinuousRealSmoothModule.sheaf I)

private def comparison :
    (restrict (TopCat.of M) (algebraMap ℤ ℝ)).obj (model I) ≅
      ContinuousFunctionsModule.sheaf (TopCat.of M) ℝ := by
  let F := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℤ)
  apply F.preimageIso
  refine NatIso.ofComponents (fun U => ?_) ?_
  · let A := (F.obj ((restrict (TopCat.of M) (algebraMap ℤ ℝ)).obj (model I))).obj U
    let B := (F.obj (ContinuousFunctionsModule.sheaf (TopCat.of M) ℝ)).obj U
    change A ≅ B
    refine @LinearEquiv.toModuleIso ℤ _ A B A.isAddCommGroup B.isAddCommGroup A.isModule B.isModule {
      toFun := fun f => f
      invFun := fun f => f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun n f => by
        apply ContinuousMap.ext
        intro x
        let g : C(U.unop, ℝ) := f
        change (n : ℝ) * g x = n • g x
        rw [zsmul_eq_mul] }
  · intro U V f
    apply ConcreteCategory.hom_ext
    intro a
    rfl

include I hM in
/-- Positive derived global sections of real continuous functions vanish
on a sigma-compact Hausdorff smooth manifold, also with integral scalars. -/
theorem acyclic [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] :
    NativeGlobalSectionsAcyclic ℤ (TopCat.of M)
      (ContinuousFunctionsModule.sheaf (TopCat.of M) ℝ) := by
  intro n
  let f := algebraMap ℤ ℝ
  have hf : f.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have h : IsZero ((nativeDerivedGlobalSections ℝ (TopCat.of M) (n+1)).obj (model I)) :=
    smoothModuleRealForget_positive_derivedGlobalSections_isZero I (ContinuousRealSmoothModule.sheaf I) n
  have h' := (ModuleCat.restrictScalars f).map_isZero h
  exact h'.of_iso (((nativeDerivedGlobalSections ℤ (TopCat.of M) (n+1)).mapIso
    (comparison I)).symm ≪≫ RestrictionAcyclicity.objectIso (TopCat.of M) f hf (model I) (n+1))

#print axioms acyclic

end CodexAIGC.ContinuousRealAcyclic
