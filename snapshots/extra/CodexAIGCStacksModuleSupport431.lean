import CodexAIGCStacksFiniteTypeStalkSupportPullback0815
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.Stalks

/-!
The intrinsic support of the original sheaf, at its actual stalks.
The three basic definitions/proofs follow fixed-c496 Support/Defs.
Pullback support uses the existing actual431 finite-type stalk theorem.
No finite presentation or Noetherian assumption is added.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace Opposite
universe u

namespace SheafOfModules

/-- The actual sheaf support: a stalk has a nonzero element. -/
def supp {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}
    (F : SheafOfModules.{u} R) : Set X :=
  {x | ∃ a : (show TopCat.Presheaf Ab.{u} X from F.val.presheaf).stalk x, a ≠ 0}

lemma mem_supp_iff_nontrivial_stalk {X : TopCat.{u}}
    {R : TopCat.Sheaf RingCat.{u} X} (F : SheafOfModules.{u} R) (x : X) :
    x ∈ supp F ↔
      Nontrivial ((show TopCat.Presheaf Ab.{u} X from F.val.presheaf).stalk x) :=
  (nontrivial_iff_exists_ne (0 : _)).symm

lemma supp_eq_of_iso {X : AlgebraicGeometry.Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    supp M = supp N := by
  ext x
  refine ((mem_supp_iff_nontrivial_stalk M x).trans ?_).trans
    (mem_supp_iff_nontrivial_stalk N x).symm
  exact Equiv.nontrivial_congr ((AlgebraicGeometry.Scheme.Modules.toPresheaf X ⋙
    TopCat.Presheaf.stalkFunctor Ab.{u} x).mapIso e).addCommGroupIsoToAddEquiv.toEquiv

end SheafOfModules

namespace CodexAIGC.Stacks.Modules

lemma supp_pullback {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X)
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] :
    SheafOfModules.supp ((AlgebraicGeometry.Scheme.Modules.pullback f).obj F) =
      f ⁻¹' SheafOfModules.supp F := by
  ext y
  exact (SheafOfModules.mem_supp_iff_nontrivial_stalk _ y).trans
    ((AffineModules.nontrivial_pullback_stalk_iff f F y).trans
      (SheafOfModules.mem_supp_iff_nontrivial_stalk F (f y)).symm)

end CodexAIGC.Stacks.Modules

#print axioms SheafOfModules.supp
#print axioms SheafOfModules.mem_supp_iff_nontrivial_stalk
#print axioms SheafOfModules.supp_eq_of_iso
#print axioms CodexAIGC.Stacks.Modules.supp_pullback
