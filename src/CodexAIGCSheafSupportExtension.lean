import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.Grp.Limits

/-! Extending a section by zero over a second open is a consequence of
actual sheaf gluing. The overlap-vanishing hypothesis is the local support
condition, not the existence of a global extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopCat TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SheafSupportExtension
universe u
variable {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)

theorem exists_extension_by_zero (U V W : Opens X)
    (hUW : U ≤ W) (hVW : V ≤ W) (hcover : W ≤ U ⊔ V)
    (s : F.obj.obj (op U))
    (hzero : F.obj.map (Opens.infLELeft U V).op s = 0) :
    ∃ t : F.obj.obj (op W),
      F.obj.map (homOfLE hUW).op t = s ∧
      F.obj.map (homOfLE hVW).op t = 0 := by
  let O : Bool → Opens X := fun b => if b then U else V
  let a : ∀ b, F.obj.obj (op (O b)) := fun b => by
    cases b
    · exact 0
    · exact s
  have hc : TopCat.Presheaf.IsCompatible F.obj O a := by
    intro i j
    cases i <;> cases j
    · change (F.obj.map (Opens.infLELeft V V).op).hom 0 =
        (F.obj.map (Opens.infLERight V V).op).hom 0
      rw [AddMonoidHom.map_zero, AddMonoidHom.map_zero]
    · change (F.obj.map (Opens.infLELeft V U).op).hom 0 =
        (F.obj.map (Opens.infLERight V U).op).hom s
      rw [AddMonoidHom.map_zero]
      have hh := congrArg (F.obj.map (homOfLE (le_of_eq (inf_comm V U))).op) hzero
      rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp] at hh
      have he : (Opens.infLELeft U V).op ≫ (homOfLE (le_of_eq (inf_comm V U))).op = (Opens.infLERight V U).op := Subsingleton.elim _ _
      rw [he] at hh
      exact (F.obj.map (homOfLE (le_of_eq (inf_comm V U))).op).hom.map_zero.symm.trans hh.symm
    · change (F.obj.map (Opens.infLELeft U V).op).hom s =
        (F.obj.map (Opens.infLERight U V).op).hom 0
      rw [AddMonoidHom.map_zero]
      exact hzero
    · rfl
  let hi : ∀ b, O b ⟶ W := fun b => by
    cases b
    · exact homOfLE hVW
    · exact homOfLE hUW
  have hcov : W ≤ iSup O := by
    apply hcover.trans
    apply sup_le
    · exact le_iSup_of_le true (by simp [O])
    · exact le_iSup_of_le false (by simp [O])
  obtain ⟨t,ht,_⟩ := F.existsUnique_gluing' O W hi hcov a hc
  exact ⟨t,by simpa [O,a,hi] using ht true,
    by simpa [O,a,hi] using ht false⟩

end CodexAIGC.MixedHodge.SheafSupportExtension






