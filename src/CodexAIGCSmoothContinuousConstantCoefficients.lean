import CodexAIGCSmoothContinuousSheafComparison
import CodexAIGCManifoldConstantZeroForms

/-! Actual coefficient and constant-sheaf isomorphisms between the lifted
real coefficient of the smooth augmentation and the native real coefficient.
The coefficient change does not identify their carriers by definitional equality. -/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular

def liftedRealCoefficientEquiv : ULift ℝ ≃ₗ[ℝ] ℝ where
  toFun := ULift.down
  invFun := ULift.up
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def liftedRealCoefficientIso : ModuleCat.of ℝ (ULift ℝ) ≅ ModuleCat.of ℝ ℝ where
  hom := ModuleCat.ofHom liftedRealCoefficientEquiv.toLinearMap
  inv := ModuleCat.ofHom liftedRealCoefficientEquiv.symm.toLinearMap
  hom_inv_id := by apply ConcreteCategory.hom_ext; intro x; cases x; rfl
  inv_hom_id := by apply ConcreteCategory.hom_ext; intro x; rfl

def liftedRealConstantSheafIso (M : Type) [TopologicalSpace M] :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).obj
        (ModuleCat.of ℝ (ULift ℝ)) ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).obj
        (ModuleCat.of ℝ ℝ) :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).mapIso
    liftedRealCoefficientIso

@[simp] lemma liftedRealCoefficientIso_apply (x : ULift ℝ) :
    liftedRealCoefficientIso.hom x = x.down := rfl
end CodexAIGC.MixedHodge.SmoothSingular
