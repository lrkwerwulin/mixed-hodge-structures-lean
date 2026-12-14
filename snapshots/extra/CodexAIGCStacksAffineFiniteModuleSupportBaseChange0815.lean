import CodexAIGCStacksCokernelFibreSupport0815
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.TensorProduct.Finite

/-! Support of a finite module on an affine base change. Use
the residue-field criterion for the reverse inclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace CodexAIGC.Stacks

set_option maxHeartbeats 9400000 in
/-- The support of the actual scalar extension is the inverse
image of the support of the finite module. -/
theorem mem_support_baseChange_iff_of_finite
    {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (q : PrimeSpectrum B) :
    q ∈ Module.support B (B ⊗[A] M) ↔
      PrimeSpectrum.comap (algebraMap A B) q ∈ Module.support A M := by
  classical
  constructor
  · exact not_imp_not.mp (notMem_support_baseChange_of_comap_notMem q)
  · intro hp
    let p := PrimeSpectrum.comap (algebraMap A B) q
    let K := p.asIdeal.ResidueField
    let L := q.asIdeal.ResidueField
    let j : K →+* L := Ideal.ResidueField.map p.asIdeal q.asIdeal (algebraMap A B) rfl
    letI : Algebra K L := j.toAlgebra
    letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap A L a = j (algebraMap A K a)
      rw [show j = _ from rfl, Ideal.ResidueField.map_algebraMap]
      exact IsScalarTower.algebraMap_apply A B L a
    letI : Nontrivial (K ⊗[A] M) :=
      (Module.mem_support_iff_nontrivial_residueField_tensorProduct p).mp hp
    let e₁ : L ⊗[K] (K ⊗[A] M) ≃ₗ[L] L ⊗[A] M :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange A K L L M
    let e₂ : L ⊗[B] (B ⊗[A] M) ≃ₗ[L] L ⊗[A] M :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange A B L L M
    have hι : Function.Injective
        (TensorProduct.mk K L (K ⊗[A] M) (1 : L)) :=
      Module.Flat.tensorProduct_mk_injective (R := K) (S := L) (M := K ⊗[A] M)
    letI : Nontrivial (L ⊗[K] (K ⊗[A] M)) := hι.nontrivial
    letI : Nontrivial (L ⊗[A] M) := e₁.symm.toEquiv.nontrivial
    exact (Module.mem_support_iff_nontrivial_residueField_tensorProduct q).mpr
      e₂.toEquiv.nontrivial

end CodexAIGC.Stacks

#print axioms CodexAIGC.Stacks.mem_support_baseChange_iff_of_finite

