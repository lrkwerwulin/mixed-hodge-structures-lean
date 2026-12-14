import CodexAIGCStacksGenericFibreResidueComparison431
import CodexAIGCStacksGeometricallyIntegralFunctionField431
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
/-!
SPDX-License-Identifier: Apache-2.0
Source-only unfrozen draft; no kernel, native or independent-acceptance claim.
The full fixed-c496 GenericResidueFieldIsDomainTensor definition is retained, including R,
the same X/f/hgen, local finite type, quasi-compactness and the exact residueFieldAlgebraOfEq.
The original Step-B theorem keeps its complete statement. Its alternative proof uses actual
geometric integrality, the true generic fibre/function field, and the original compatible
genericFiberResidueFieldMap. Neither the full shrinking Tag0559 nor its unported consumers
are claimed here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat TopologicalSpace
open scoped TensorProduct
universe u

namespace AlgebraicGeometry
def GenericResidueFieldIsDomainTensor : Prop :=
  ∀ (R : CommRingCat.{u}) [IsDomain R] {X : Scheme.{u}} (f : X ⟶ Spec R) [IsIntegral X]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (hgen : f (genericPoint X) = genericPoint (Spec R)),
      GeometricallyIrreducible (f.fiberToSpecResidueField (genericPoint (Spec R))) →
      GeometricallyReduced (f.fiberToSpecResidueField (genericPoint (Spec R))) →
      letI := residueFieldAlgebraOfEq f hgen
      IsDomain (X.residueField (genericPoint X) ⊗[(Spec R).residueField (genericPoint (Spec R))]
        AlgebraicClosure ((Spec R).residueField (genericPoint (Spec R))))


/-- The actual generic residue field of a geometrically integral scheme remains a domain
under every field extension, for the original action through global evaluation. -/
theorem isDomain_residueField_genericPoint_tensor_of_geometricallyIntegral
    (k : Type u) [Field k] {Y : Scheme.{u}} (h : Y ⟶ Spec (.of k))
    [GeometricallyIntegral h] :
    letI : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton h
    letI : Algebra k (Y.residueField (genericPoint Y)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫
        Y.Γevaluation (genericPoint Y)).hom.toAlgebra
    ∀ (K : Type u) [Field K] [Algebra k K],
      IsDomain (Y.residueField (genericPoint Y) ⊗[k] K) := by
  letI : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton h
  letI : Algebra k Y.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫
      Y.presheaf.germ ⊤ (genericPoint Y) (by simp)).hom.toAlgebra
  letI : Algebra k (Y.residueField (genericPoint Y)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫
      Y.Γevaluation (genericPoint Y)).hom.toAlgebra
  intro K _ _
  have : IsDomain (Y.functionField ⊗[k] K) :=
    CodexAIGC.Stacks.GIFunctionField431.isDomain_functionField_tensor k h K
  have : IsIso (Y.residue (genericPoint Y)) := isIso_residue_genericPoint Y
  let e : Y.functionField ≃ₐ[k] Y.residueField (genericPoint Y) :=
    AlgEquiv.ofRingEquiv
      (f := (asIso (Y.residue (genericPoint Y))).commRingCatIsoToRingEquiv)
      fun _ ↦ rfl
  let eT := Algebra.TensorProduct.congr e (AlgEquiv.refl (R := k) (A₁ := K))
  exact eT.symm.toRingEquiv.injective.isDomain _

theorem genericResidueFieldIsDomainTensor : GenericResidueFieldIsDomainTensor.{u} := by
  intro R _ X f _ _ _ hgen hgi hgr
  have := hgi
  have := hgr
  have : GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint (Spec R))) :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  have : IsIntegral (f.fiber (genericPoint (Spec R))) :=
    GeometricallyIntegral.isIntegral_of_subsingleton
      (f.fiberToSpecResidueField (genericPoint (Spec R)))
  let algFib : Algebra ↥((Spec R).residueField (genericPoint (Spec R)))
      ↥((f.fiber (genericPoint (Spec R))).residueField
        (genericPoint (f.fiber (genericPoint (Spec R))))) :=
    ((Scheme.ΓSpecIso ((Spec R).residueField (genericPoint (Spec R)))).inv ≫
      (f.fiberToSpecResidueField (genericPoint (Spec R))).appTop ≫
      (f.fiber (genericPoint (Spec R))).Γevaluation
        (genericPoint (f.fiber (genericPoint (Spec R))))).hom.toAlgebra
  have hdom : IsDomain
      ((f.fiber (genericPoint (Spec R))).residueField
        (genericPoint (f.fiber (genericPoint (Spec R)))) ⊗[
          (Spec R).residueField (genericPoint (Spec R))]
        AlgebraicClosure ((Spec R).residueField (genericPoint (Spec R)))) :=
    isDomain_residueField_genericPoint_tensor_of_geometricallyIntegral
      ((Spec R).residueField (genericPoint (Spec R)))
      (f.fiberToSpecResidueField (genericPoint (Spec R)))
      (AlgebraicClosure ((Spec R).residueField (genericPoint (Spec R))))
  let _ := residueFieldAlgebraOfEq f hgen
  let e : ↥(X.residueField (genericPoint X)) ≃ₐ[↥((Spec R).residueField
        (genericPoint (Spec R)))]
      ↥((f.fiber (genericPoint (Spec R))).residueField
        (genericPoint (f.fiber (genericPoint (Spec R))))) :=
    AlgEquiv.ofRingEquiv
      (f := (asIso (genericFiberResidueFieldMap f hgen)).commRingCatIsoToRingEquiv)
      fun r ↦ congrArg
        (fun φ : (Spec R).residueField (genericPoint (Spec R)) ⟶
          (f.fiber (genericPoint (Spec R))).residueField
            (genericPoint (f.fiber (genericPoint (Spec R)))) ↦ φ.hom r)
        (residueFieldMapOfEq_comp_genericFiberResidueFieldMap f hgen)
  exact Function.Injective.isDomain
    (Algebra.TensorProduct.congr e
      (AlgEquiv.refl
        (R := ↥((Spec R).residueField (genericPoint (Spec R))))
        (A₁ := AlgebraicClosure ↥((Spec R).residueField (genericPoint (Spec R)))))).toRingHom
    (Algebra.TensorProduct.congr e _).injective


end AlgebraicGeometry

#print axioms AlgebraicGeometry.GenericResidueFieldIsDomainTensor
#print axioms AlgebraicGeometry.isDomain_residueField_genericPoint_tensor_of_geometricallyIntegral
#print axioms AlgebraicGeometry.genericResidueFieldIsDomainTensor
