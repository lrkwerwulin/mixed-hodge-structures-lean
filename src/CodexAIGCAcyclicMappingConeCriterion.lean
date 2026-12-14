import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-! Prepared, unverified: the actual mapping cone is acyclic exactly when
its source chain map is a quasi-isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AcyclicResolution
open CategoryTheory CategoryTheory.Limits
universe u
variable {A : Type u} [Category A] [Abelian A]

lemma mappingCone_acyclic_iff_quasiIso
    {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    (CochainComplex.mappingCone f).Acyclic ↔ QuasiIso f := by
  let T := CochainComplex.mappingCone.triangleh f
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  have hh := (HomotopyCategory.subcategoryAcyclic A).trW_iff_of_distinguished T hT
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic A] at hh
  change HomotopyCategory.quasiIso A (.up ℤ)
    ((HomotopyCategory.quotient A (.up ℤ)).map f) ↔
    HomotopyCategory.subcategoryAcyclic A
      ((HomotopyCategory.quotient A (.up ℤ)).obj (CochainComplex.mappingCone f)) at hh
  rw [HomotopyCategory.quotient_map_mem_quasiIso_iff] at hh
  exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic
    (CochainComplex.mappingCone f)).symm.trans hh.symm

end CodexAIGC.MixedHodge.AcyclicResolution
