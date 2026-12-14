import Mathlib.Topology.Instances.Real.Lemmas
import CodexAIGCContinuousFunctionsModule
import CodexAIGCNativeFlatSheafExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.ContinuousRealFieldStructure

open CategoryTheory TopologicalSpace Opposite
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients

variable (X : TopCat)

private def presheaf : TopCat.Presheaf (ModuleCat ℝ) X where
  obj U := ModuleCat.of ℝ C(U.unop, ℝ)
  map {U V} i := ModuleCat.ofHom
    { toFun := fun s => s.comp (((Opens.toTopCat X).map i.unop).hom)
      map_add' := by intro f g; ext x; rfl
      map_smul' := by intro k f; ext x; rfl }
  map_id := by intro U; ext f x; rfl
  map_comp := by intro U V W i j; ext f x; rfl

private def forgetIso :
    presheaf X ⋙ forget (ModuleCat ℝ) ≅ TopCat.presheafToTop X (TopCat.of ℝ) :=
  NatIso.ofComponents (fun U =>
    { hom := ↾fun (f : C(U.unop, ℝ)) => TopCat.ofHom f
      inv := ↾fun f => f.hom }) (by intro U V i; rfl)

/-- The genuine continuous real-valued sections with pointwise real scalars. -/
def sheaf : ModuleSheaf ℝ X :=
  ⟨presheaf X, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget (ModuleCat ℝ)) _).2
    (TopCat.Presheaf.isSheaf_of_iso (forgetIso X).symm
      (TopCat.sheafToTop (X := X) (TopCat.of ℝ)).property)⟩

/-- Restricting these real scalars recovers the exact middle coefficient
sheaf in the integral continuous-circle sequence. -/
def restrictIso :
    (restrict X (algebraMap ℤ ℝ)).obj (sheaf X) ≅ ContinuousFunctionsModule.sheaf X ℝ := by
  let F := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat ℤ)
  apply F.preimageIso
  refine NatIso.ofComponents (fun U => ?_) ?_
  · let A := (F.obj ((restrict X (algebraMap ℤ ℝ)).obj (sheaf X))).obj U
    let B := (F.obj (ContinuousFunctionsModule.sheaf X ℝ)).obj U
    change A ≅ B
    refine @LinearEquiv.toModuleIso ℤ _ A B A.isAddCommGroup B.isAddCommGroup A.isModule B.isModule
      { toFun := fun f => f
        invFun := fun f => f
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := ?_ }
    intro n f
    apply ContinuousMap.ext
    intro x
    let g : C(U.unop, ℝ) := f
    change (n : ℝ) * g x = n • g x
    rw [zsmul_eq_mul]
  · intro U V f
    apply ConcreteCategory.hom_ext
    intro a
    rfl

#print axioms restrictIso

end CodexAIGC.ContinuousRealFieldStructure
