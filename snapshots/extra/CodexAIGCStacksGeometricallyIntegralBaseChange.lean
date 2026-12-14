import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Stacks Tag 05DX and the base-change step of Tag 0810
in AxiomMath/Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b.
GeometricallyIntegral/Defs.lean SHA-256 60bc8aa5272c2bc4955dd59a96f0749d57f576eb40f6c259f30518e20086cfd7
Flat/BlowupGeometricallyIntegralFibres.lean SHA-256 f74faf2284f6f750e86971016f9162adb4ef375b3161e08f5a87f560b6a1bcc2
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CommRingCat TensorProduct

universe u

namespace CodexAIGC.Stacks

/-- Geometric integrality of the structure morphism of the affine scheme. -/
abbrev IsGeometricallyIntegral (k S : Type u) [Field k] [CommRing S] [Algebra k S] : Prop :=
  GeometricallyIntegral (Spec.map (ofHom (algebraMap k S)))

instance integral_isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (AlgebraicGeometry.IsIntegral (X := ·)) :=
  ⟨fun e h => @AlgebraicGeometry.IsIntegral.of_isIso _ _ h e.hom inferInstance⟩

/-- An affine algebra over a field is geometrically integral precisely when
its scalar extension to every field extension is a domain. -/
theorem isGeometricallyIntegral_iff_isDomain_tensorProduct
    (k S : Type u) [Field k] [CommRing S] [Algebra k S] :
    IsGeometricallyIntegral k S ↔
      ∀ (K : Type u) [Field K] [Algebra k K], IsDomain (S ⊗[k] K) := by
  rw [IsGeometricallyIntegral, geometricallyIntegral_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [← affine_isIntegral_iff (.of (S ⊗[k] K))]
  exact ObjectProperty.prop_iff_of_iso _ (pullbackSpecIso k S K)

/-- Geometric integrality gives integrality over the original field. -/
theorem isDomain_of_geometricallyIntegral (k S : Type u) [Field k] [CommRing S] [Algebra k S]
    (h : IsGeometricallyIntegral k S) : IsDomain S := by
  letI : IsDomain (S ⊗[k] k) :=
    (isGeometricallyIntegral_iff_isDomain_tensorProduct k S).mp h k
  exact (Algebra.TensorProduct.rid k k S).symm.toRingEquiv.injective.isDomain _

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **Geometrically integral fibres survive base change of the base.**  If every fibre of `S` over
`R` is geometrically integral, then for every prime `p'` of an `R`-algebra `A` the fibre of
`S ⊗[R] A` over `p'` is a domain.

The fibre over `p'` is the base change along `κ(p) → κ(p')` of the fibre over `p = p' ∩ R`, which
is a domain precisely because the latter is *geometrically* integral. -/
theorem isDomain_fiber_baseChange {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A]
    (hfibre : ∀ (p : Ideal R) (hp : p.IsPrime),
      letI := hp
      IsGeometricallyIntegral p.ResidueField (p.Fiber S))
    (p' : Ideal A) [p'.IsPrime] :
    letI : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
    IsDomain (p'.Fiber (S ⊗[R] A)) := by
  let B := S ⊗[R] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  let p : Ideal R := p'.comap (algebraMap R A)
  let : p.IsPrime := Ideal.IsPrime.comap (algebraMap R A)
  let : Algebra p.ResidueField p'.ResidueField :=
    (Ideal.ResidueField.mapₐ p p' (Algebra.ofId R A) rfl).toRingHom.toAlgebra
  let : Module p.ResidueField p'.ResidueField :=
    (inferInstance : Algebra p.ResidueField p'.ResidueField).toModule
  let : IsScalarTower R p.ResidueField p'.ResidueField :=
    .of_algebraMap_eq fun x ↦
      ((Ideal.ResidueField.mapₐ p p' (Algebra.ofId R A) rfl).commutes x).symm
  let : Algebra.IsPushout R S A B := inferInstance
  let e : (p'.ResidueField ⊗[p.ResidueField] p.Fiber S) ≃+* p'.Fiber B :=
    (Algebra.TensorProduct.cancelBaseChange R p.ResidueField p'.ResidueField
      p'.ResidueField S).toRingEquiv.trans
      ((Algebra.TensorProduct.comm R p'.ResidueField S).toRingEquiv.trans
        ((Algebra.IsPushout.cancelBaseChangeAlg R S A B p'.ResidueField).symm.toRingEquiv.trans
          (Algebra.TensorProduct.comm A B p'.ResidueField).toRingEquiv))
  have hright : IsDomain (p.Fiber S ⊗[p.ResidueField] p'.ResidueField) :=
    (isGeometricallyIntegral_iff_isDomain_tensorProduct
      p.ResidueField (p.Fiber S)).mp (hfibre p inferInstance) p'.ResidueField
  have hleft : IsDomain (p'.ResidueField ⊗[p.ResidueField] p.Fiber S) :=
    (Algebra.TensorProduct.comm p.ResidueField p'.ResidueField
      (p.Fiber S)).toRingEquiv.injective.isDomain _
  exact e.symm.injective.isDomain _

end CodexAIGC.Stacks

#print axioms CodexAIGC.Stacks.isGeometricallyIntegral_iff_isDomain_tensorProduct
#print axioms CodexAIGC.Stacks.isDomain_of_geometricallyIntegral
#print axioms CodexAIGC.Stacks.isDomain_fiber_baseChange
