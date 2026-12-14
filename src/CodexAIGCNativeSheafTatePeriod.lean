import CodexAIGCTatePeriodAction
import CodexAIGCNativeSheafIntegerTateTensor

/-! Prepared: literal period action on native complex-module sheaves and
whole complexes. Only actual sectionwise complex linearity is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafTatePeriod
open CategoryTheory TopologicalSpace
variable (X : TopCat)
abbrev SheafCategory := Sheaf (Opens.grothendieckTopology X) (ModuleCat ℂ)

def sheafIso (S : SheafCategory X) (k : ℤ) : S ≅ S where
  hom := ObjectProperty.homMk {
    app U := (TatePeriodAction.equiv (S.obj.obj U) k).toModuleIso.hom
    naturality := by
      intro U V f
      apply ModuleCat.hom_ext
      ext x
      exact ((S.obj.map f).hom.map_smul (TateComplexLattice.period k) x).symm }
  inv := ObjectProperty.homMk {
    app U := (TatePeriodAction.equiv (S.obj.obj U) k).toModuleIso.inv
    naturality := by
      intro U V f
      apply ModuleCat.hom_ext
      ext x
      exact ((S.obj.map f).hom.map_smul (TateComplexLattice.period (-k)) x).symm }
  hom_inv_id := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (TatePeriodAction.equiv (S.obj.obj U) k).toModuleIso.hom_inv_id
  inv_hom_id := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (TatePeriodAction.equiv (S.obj.obj U) k).toModuleIso.inv_hom_id

def sheafNatIso (k : ℤ) : 𝟭 (SheafCategory X) ≅ 𝟭 (SheafCategory X) :=
  NatIso.ofComponents (fun S => sheafIso X S k) (by
    intro S T f
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    ext x
    exact ((f.hom.app U).hom.map_smul (TateComplexLattice.period k) x).symm)

def complexIso (C : CochainComplex (SheafCategory X) ℤ) (k : ℤ) : C ≅ C :=
  (NatIso.mapHomologicalComplex (sheafNatIso X k) (ComplexShape.up ℤ)).app C

end CodexAIGC.MixedHodge.NativeSheafTatePeriod