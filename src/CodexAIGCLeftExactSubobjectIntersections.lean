import Mathlib.CategoryTheory.Abelian.Basic
import CodexAIGCExactFunctorSubobjectMap
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Prepared, unverified: finite-limit preservation alone transports
subobject intersections. No homology or cokernel preservation is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [PreservesFiniteLimits F] [F.PreservesMonomorphisms] {A : C}

theorem leftExact_mappedSubobject_inf (P Q : Subobject A) :
    mappedSubobject F (P ⊓ Q) = mappedSubobject F P ⊓ mappedSubobject F Q := by
  apply le_antisymm
  · exact le_inf (mappedSubobject_monotone F inf_le_left)
      (mappedSubobject_monotone F inf_le_right)
  · let S := mappedSubobject F P ⊓ mappedSubobject F Q
    let a := Subobject.ofLE S (mappedSubobject F P) inf_le_left ≫
      (mappedSubobjectIso F P).hom
    let b := Subobject.ofLE S (mappedSubobject F Q) inf_le_right ≫
      (mappedSubobjectIso F Q).hom
    have hab : a ≫ F.map P.arrow = b ≫ F.map Q.arrow := by
      simp only [a,b,Category.assoc,mappedSubobjectIso_hom_arrow,Subobject.ofLE_arrow]
    let hpb := F.map_isPullback (Subobject.inf_isPullback P Q)
    let l := hpb.lift a b hab
    have hfac : l ≫ F.map (P ⊓ Q).arrow = S.arrow := by
      rw [← Subobject.ofLE_arrow (inf_le_left : P ⊓ Q ≤ P),Functor.map_comp,
        ← Category.assoc]
      dsimp only [l]
      rw [hpb.lift_fst]
      simp only [a,Category.assoc,mappedSubobjectIso_hom_arrow,Subobject.ofLE_arrow]
    simpa only [S,mappedSubobject,Subobject.mk_arrow] using
      (Subobject.mk_le_mk_of_comm l hfac)


end CodexAIGC.MixedHodge.ExactFunctorFiltrations
