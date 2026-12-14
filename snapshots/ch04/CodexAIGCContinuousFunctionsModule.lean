import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.ContinuousFunctionsModule

open CategoryTheory TopologicalSpace Opposite

variable (X : TopCat)
variable (A : Type) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

/-- Continuous functions into a topological abelian group, with the
canonical integer-module structure on sections. -/
def presheaf : TopCat.Presheaf (ModuleCat ℤ) X where
  obj U := ModuleCat.of ℤ C(U.unop, A)
  map {U V} i := ModuleCat.ofHom
    { toFun := fun s => s.comp (((Opens.toTopCat X).map i.unop).hom)
      map_add' := by intro f g; ext x; rfl
      map_smul' := by intro k f; ext x; rfl }
  map_id := by intro U; ext f x; rfl
  map_comp := by intro U V W i j; ext f x; rfl

private def forgetIso :
    presheaf X A ⋙ forget (ModuleCat ℤ) ≅ TopCat.presheafToTop X (TopCat.of A) :=
  NatIso.ofComponents (fun U =>
    { hom := ↾fun (f : C(U.unop,A)) => TopCat.ofHom f
      inv := ↾fun f => f.hom }) (by intro U V i; rfl)

/-- The module-valued sheaf has the same underlying gluing as Mathlib's
sheaf of continuous maps. -/
def sheaf : TopCat.Sheaf (ModuleCat ℤ) X :=
  ⟨presheaf X A, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget (ModuleCat ℤ)) _).2
    (TopCat.Presheaf.isSheaf_of_iso (forgetIso X A).symm (TopCat.sheafToTop (X := X) (TopCat.of A)).property)⟩

variable {A} {B : Type} [TopologicalSpace B] [AddCommGroup B] [IsTopologicalAddGroup B]

/-- Postcomposition by a continuous additive homomorphism. -/
def map (f : ContinuousAddMonoidHom A B) : sheaf X A ⟶ sheaf X B where
  hom :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun s => f.toContinuousMap.comp s
          map_add' := by intro a b; ext x; exact f.map_add _ _
          map_smul' := by intro n a; ext x; exact map_zsmul f n (a x) }
      naturality := by intro U V i; ext s x; rfl }

#print axioms sheaf
#print axioms map

end CodexAIGC.ContinuousFunctionsModule

