import CodexAIGCStacksGeometricallyIntegralBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

/-!
SPDX-License-Identifier: Apache-2.0

Actual bottom input of the fixed-c496 proof of Tag0559: a domain after one
algebraic-closure base change gives the original algebra geometric reducedness.
The arbitrary algebraic closure and the original K/L action are retained. The
431 native field criterion replaces the later Stacks geometric-reducedness
TFAE; no new definition or expected reducedness assumption is used. The second
result consumes the existing actual affine geometric-integrality predicate.
This source does not claim geometric spreading, Tag057J or Tag057K.
-/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

universe u v w

namespace CodexAIGC.Stacks.GenericFibreReducedTensor431

/-- The original tensor algebra over an arbitrary algebraic closure is
isomorphic to the native algebraic-closure tensor, with its original K action. -/
private theorem reduced_tensorClosure_iff (K : Type u) [Field K]
    (L : Type v) [CommRing L] [Algebra K L]
    (Kbar : Type w) [Field Kbar] [Algebra K Kbar] [IsAlgClosure K Kbar] :
    IsReduced (AlgebraicClosure K ⊗[K] L) ↔ IsReduced (L ⊗[K] Kbar) := by
  let e : AlgebraicClosure K ≃ₐ[K] Kbar := IsAlgClosure.equiv K _ _
  let E : (AlgebraicClosure K ⊗[K] L) ≃ₐ[K] (L ⊗[K] Kbar) :=
    (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := K) (A₁ := L))).trans
      (Algebra.TensorProduct.comm K Kbar L)
  constructor
  · intro h
    letI := h
    exact isReduced_of_injective E.symm.toRingHom E.symm.injective
  · intro h
    letI := h
    exact isReduced_of_injective E.toRingHom E.injective

/-- Fixed-c496 GenericFibre/GeometricallyReducedOfTensor, preserving its full
K/L/Kbar statement and discharging the actual native431 geometric condition. -/
theorem isGeometricallyReduced_of_isDomain_tensor_isAlgClosure
    (K : Type u) [Field K] (L : Type v) [CommRing L] [Algebra K L]
    (Kbar : Type w) [Field Kbar] [Algebra K Kbar] [IsAlgClosure K Kbar]
    (h : IsDomain (L ⊗[K] Kbar)) : Algebra.IsGeometricallyReduced K L := by
  letI := h
  have hred : IsReduced (L ⊗[K] Kbar) := isReduced_of_noZeroDivisors
  exact (Algebra.isGeometricallyReduced_field_iff K L).mpr
    ((reduced_tensorClosure_iff K L Kbar).mpr hred)

/-- The existing geometric integrality of the actual affine structure map
produces the native algebra geometric-reducedness input needed below0559. -/
theorem isGeometricallyReduced_of_actual_affine_geometricallyIntegral
    (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    (h : CodexAIGC.Stacks.IsGeometricallyIntegral K A) :
    Algebra.IsGeometricallyReduced K A := by
  have hdom : IsDomain (A ⊗[K] AlgebraicClosure K) :=
    (CodexAIGC.Stacks.isGeometricallyIntegral_iff_isDomain_tensorProduct K A).mp h
      (AlgebraicClosure K)
  exact isGeometricallyReduced_of_isDomain_tensor_isAlgClosure K A (AlgebraicClosure K) hdom

end CodexAIGC.Stacks.GenericFibreReducedTensor431

#print axioms CodexAIGC.Stacks.GenericFibreReducedTensor431.isGeometricallyReduced_of_isDomain_tensor_isAlgClosure
#print axioms CodexAIGC.Stacks.GenericFibreReducedTensor431.isGeometricallyReduced_of_actual_affine_geometricallyIntegral
