import CodexAIGCStacksGenericFibreFunctionFieldMap431
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
/-!
SPDX-License-Identifier: Apache-2.0
Source-only unfrozen draft; no kernel, native or independent-acceptance claim.
The original generic-point comparison, its actual residue-field map and its scalar square
are retained. The missing fibre_fac rewrite is replaced by the actual native pullback.condition.
The preimmersion residue-isomorphism theorem retains its original full statement and has a
closed quotient-surjectivity proof; no residue-isomorphism hypothesis is added.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat TopologicalSpace
open scoped TensorProduct
universe u

namespace AlgebraicGeometry
/-- The original full preimmersion statement, proved directly from its actual surjective stalk maps. -/
theorem isIso_residueFieldMap_of_isPreimmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsPreimmersion f] (x : X) : IsIso (f.residueFieldMap x) := by
  have hsurj : Function.Surjective (f.residueFieldMap x).hom := by
    intro a
    obtain ⟨b, rfl⟩ := X.residue_surjective x a
    obtain ⟨c, hc⟩ := f.stalkMap_surjective x b
    refine ⟨Y.residue (f x) c, ?_⟩
    change X.residue x ((f.stalkMap x).hom c) = X.residue x b
    exact congrArg (X.residue x) hc
  exact ((RingEquiv.ofBijective (f.residueFieldMap x).hom
    ⟨(f.residueFieldMap x).hom.injective, hsurj⟩).toCommRingCatIso
      (R := Y.residueField (f x)) (S := X.residueField x)).isIso_hom

@[reassoc]
theorem Γevaluation_residueFieldCongr_inv {Y : Scheme.{u}} {y z : Y} (h : y = z) :
    Y.Γevaluation z ≫ (Y.residueFieldCongr h).inv = Y.Γevaluation y := by
  subst h
  simp

/-- The canonical morphism from the spectrum of a residue field of an affine scheme is the
spectrum of the canonical map of the base ring into that residue field. -/
theorem fromSpecResidueField_eq_specMap (R : CommRingCat.{u}) (x : Spec R) :
    (Spec R).fromSpecResidueField x =
      Spec.map (CommRingCat.ofHom (@algebraMap ↥R ↥((Spec R).residueField x) _ _
        (specResidueFieldAlgebra R x))) := by
  have : x.asIdeal.IsPrime := x.isPrime
  have h : CommRingCat.ofHom (@algebraMap ↥R ↥((Spec R).residueField x) _ _
        (specResidueFieldAlgebra R x)) =
      CommRingCat.ofHom (algebraMap ↥R x.asIdeal.ResidueField) ≫
        (Scheme.Spec.residueFieldIso R x).inv := by
    rw [Scheme.Spec.algebraMap_residueFieldIso_inv]
    rfl
  rw [h, Spec.map_comp, Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]

/-- The canonical map of a ring into a residue field of its spectrum, read on global sections
through the canonical morphism out of the spectrum of that residue field. -/
@[reassoc]
theorem algebraMap_specResidueField_comp_ΓSpecIso_inv (R : CommRingCat.{u}) (x : Spec R) :
    CommRingCat.ofHom (@algebraMap ↥R ↥((Spec R).residueField x) _ _
        (specResidueFieldAlgebra R x)) ≫
      (Scheme.ΓSpecIso ((Spec R).residueField x)).inv =
      (Scheme.ΓSpecIso R).inv ≫ ((Spec R).fromSpecResidueField x).appTop := by
  rw [fromSpecResidueField_eq_specMap R x]
  exact Scheme.ΓSpecIso_inv_naturality _

/-- `AlgebraicGeometry.algebraMap_comp_residueFieldMapOfEq` with the algebra structure on the
residue field of the base written out, so that it can be composed on the right. -/
@[reassoc]
theorem algebraMap_comp_residueFieldMapOfEq' (R : CommRingCat.{u}) {X : Scheme.{u}}
    (f : X ⟶ Spec R) {x : X} {s : Spec R} (hs : f x = s) :
    CommRingCat.ofHom (@algebraMap ↥R ↥((Spec R).residueField s) _ _
        (specResidueFieldAlgebra R s)) ≫ f.residueFieldMapOfEq hs =
      (Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.Γevaluation x :=
  algebraMap_comp_residueFieldMapOfEq R f hs

/-- Two morphisms out of the residue field of `Spec R` at its generic point, for `R` a domain,
agree as soon as they agree on `R`. -/
theorem hom_ext_specResidueField_genericPoint (R : CommRingCat.{u}) [IsDomain R]
    {W : CommRingCat.{u}} (φ ψ : (Spec R).residueField (genericPoint (Spec R)) ⟶ W)
    (h : CommRingCat.ofHom (@algebraMap ↥R
          ↥((Spec R).residueField (genericPoint (Spec R))) _ _
          (specResidueFieldAlgebra R (genericPoint (Spec R)))) ≫ φ =
        CommRingCat.ofHom (@algebraMap ↥R
          ↥((Spec R).residueField (genericPoint (Spec R))) _ _
          (specResidueFieldAlgebra R (genericPoint (Spec R)))) ≫ ψ) : φ = ψ := by
  let _ := specResidueFieldAlgebra R (genericPoint (Spec R))
  have : IsFractionRing ↥R ↥((Spec R).residueField (genericPoint (Spec R))) :=
    isFractionRing_specResidueField_genericPoint R
  exact CommRingCat.hom_ext (IsLocalization.ringHom_ext (nonZeroDivisors ↥R)
    (congrArg CommRingCat.Hom.hom h))

section Fibre

variable {R : CommRingCat.{u}} [IsDomain R] {X : Scheme.{u}} [IrreducibleSpace X]
  (f : X ⟶ Spec R) (hgen : f (genericPoint X) = genericPoint (Spec R))

include hgen in
/-- The generic point of the generic fibre of a morphism from an irreducible scheme is carried to
the generic point of the source by the inclusion of the fibre. -/
theorem fiberι_genericPoint_fiber
    [IrreducibleSpace (f.fiber (genericPoint (Spec R)))] :
    f.fiberι (genericPoint (Spec R)) (genericPoint (f.fiber (genericPoint (Spec R)))) =
      genericPoint X := by
  obtain ⟨y, hy⟩ : genericPoint X ∈ Set.range (f.fiberι (genericPoint (Spec R))) := by
    rw [f.range_fiberι (genericPoint (Spec R))]
    exact hgen
  have hmem : genericPoint X ∈ closure ({f.fiberι (genericPoint (Spec R))
                                          (genericPoint (f.fiber (genericPoint (Spec R))))} :
      Set X) := by
    have hsub : f.fiberι (genericPoint (Spec R)) ''
          closure ({genericPoint (f.fiber (genericPoint (Spec R)))} : Set _) ⊆
        closure (f.fiberι (genericPoint (Spec R)) ''
          ({genericPoint (f.fiber (genericPoint (Spec R)))} : Set _)) :=
      image_closure_subset_closure_image (f.fiberι (genericPoint (Spec R))).continuous
    rw [Set.image_singleton] at hsub
    exact hsub ⟨y, by simp, hy⟩
  have hcl : IsGenericPoint (f.fiberι (genericPoint (Spec R))
      (genericPoint (f.fiber (genericPoint (Spec R))))) Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← genericPoint_closure X]
    exact closure_minimal (Set.singleton_subset_iff.mpr hmem) isClosed_closure
  exact hcl.eq (genericPoint_spec X)

/-- The identification of the residue field of `X` at its generic point with the residue field at
the generic point of the generic fibre, through the inclusion of the fibre. -/
noncomputable def genericFiberResidueFieldMap
    [IrreducibleSpace (f.fiber (genericPoint (Spec R)))] :
    X.residueField (genericPoint X) ⟶
      (f.fiber (genericPoint (Spec R))).residueField
        (genericPoint (f.fiber (genericPoint (Spec R)))) :=
  (X.residueFieldCongr (fiberι_genericPoint_fiber f hgen)).inv ≫
    (f.fiberι (genericPoint (Spec R))).residueFieldMap _

/-- The map `genericFiberResidueFieldMap` from the residue field of `X` at its generic point to the
residue field at the generic point of the generic fibre is an isomorphism. -/
instance isIso_genericFiberResidueFieldMap
    [IrreducibleSpace (f.fiber (genericPoint (Spec R)))] :
    IsIso (genericFiberResidueFieldMap f hgen) := by
  have : IsIso ((f.fiberι (genericPoint (Spec R))).residueFieldMap
      (genericPoint (f.fiber (genericPoint (Spec R))))) :=
    isIso_residueFieldMap_of_isPreimmersion _ _
  change IsIso ((X.residueFieldCongr (fiberι_genericPoint_fiber f hgen)).inv ≫
    (f.fiberι (genericPoint (Spec R))).residueFieldMap
      (genericPoint (f.fiber (genericPoint (Spec R)))))
  infer_instance

/-- The identification of the residue field of `X` at its generic point with the residue field at
the generic point of the generic fibre is one of algebras over the residue field of the base at
its generic point. -/
theorem residueFieldMapOfEq_comp_genericFiberResidueFieldMap
    [IrreducibleSpace (f.fiber (genericPoint (Spec R)))] :
    f.residueFieldMapOfEq hgen ≫ genericFiberResidueFieldMap f hgen =
      (Scheme.ΓSpecIso ((Spec R).residueField (genericPoint (Spec R)))).inv ≫
        (f.fiberToSpecResidueField (genericPoint (Spec R))).appTop ≫
        (f.fiber (genericPoint (Spec R))).Γevaluation
          (genericPoint (f.fiber (genericPoint (Spec R)))) := by
  refine hom_ext_specResidueField_genericPoint R _ _ ?_
  rw [genericFiberResidueFieldMap]
  have hfib : f.fiberι (genericPoint (Spec R)) ≫ f =
      f.fiberToSpecResidueField (genericPoint (Spec R)) ≫
        (Spec R).fromSpecResidueField (genericPoint (Spec R)) := pullback.condition
  have hfac : f.appTop ≫ (f.fiberι (genericPoint (Spec R))).appTop ≫
        (f.fiber (genericPoint (Spec R))).Γevaluation
          (genericPoint (f.fiber (genericPoint (Spec R)))) =
      ((Spec R).fromSpecResidueField (genericPoint (Spec R))).appTop ≫
        (f.fiberToSpecResidueField (genericPoint (Spec R))).appTop ≫
        (f.fiber (genericPoint (Spec R))).Γevaluation
          (genericPoint (f.fiber (genericPoint (Spec R)))) := by
    rw [← Category.assoc, ← Category.assoc, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
      hfib]
  simp only [algebraMap_comp_residueFieldMapOfEq'_assoc,
    Γevaluation_residueFieldCongr_inv_assoc (fiberι_genericPoint_fiber f hgen),
    Scheme.Γevaluation_naturality, algebraMap_specResidueField_comp_ΓSpecIso_inv_assoc]
  rw [hfac]

end Fibre

end AlgebraicGeometry

#print axioms AlgebraicGeometry.isIso_residueFieldMap_of_isPreimmersion
#print axioms AlgebraicGeometry.Γevaluation_residueFieldCongr_inv
#print axioms AlgebraicGeometry.fromSpecResidueField_eq_specMap
#print axioms AlgebraicGeometry.algebraMap_specResidueField_comp_ΓSpecIso_inv
#print axioms AlgebraicGeometry.algebraMap_comp_residueFieldMapOfEq'
#print axioms AlgebraicGeometry.hom_ext_specResidueField_genericPoint
#print axioms AlgebraicGeometry.fiberι_genericPoint_fiber
#print axioms AlgebraicGeometry.genericFiberResidueFieldMap
#print axioms AlgebraicGeometry.isIso_genericFiberResidueFieldMap
#print axioms AlgebraicGeometry.residueFieldMapOfEq_comp_genericFiberResidueFieldMap
