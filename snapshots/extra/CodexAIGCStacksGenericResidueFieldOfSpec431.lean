import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Localization.FractionRing
/-!
SPDX-License-Identifier: Apache-2.0
Source-only unfrozen draft; no kernel, native or independent-acceptance claim.
All six complete original fixed-c496 declarations and proof bodies are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat TopologicalSpace
open scoped TensorProduct
universe u

namespace AlgebraicGeometry

/-- On an integral scheme the local ring at the generic point is a field, so the residue map
there is an isomorphism. -/
theorem isIso_residue_genericPoint (Z : Scheme.{u}) [IsIntegral Z] :
    IsIso (Z.residue (genericPoint Z)) := by
  have hinj : Function.Injective (Z.residue (genericPoint Z)).hom := by
    change Function.Injective (IsLocalRing.residue (Z.presheaf.stalk _))
    rw [RingHom.injective_iff_ker_eq_bot, IsLocalRing.ker_residue,
      IsLocalRing.maximalIdeal_eq_bot]
  exact ((RingEquiv.ofBijective (Z.residue (genericPoint Z)).hom
    ⟨hinj, Z.residue_surjective _⟩).toCommRingCatIso
      (R := Z.presheaf.stalk (genericPoint Z))
      (S := Z.residueField (genericPoint Z))).isIso_hom

/-- The canonical algebra structure on the residue field of `Spec R` at a point, through the
global sections of `Spec R`. -/
noncomputable abbrev specResidueFieldAlgebra (R : CommRingCat.{u}) (x : Spec R) :
    Algebra R ((Spec R).residueField x) :=
  ((Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation x).hom.toAlgebra

/-- The canonical map of a ring into the residue field of its spectrum at a point factors
through the local ring there. -/
theorem specResidueFieldAlgebra_eq (R : CommRingCat.{u}) [IsDomain R] :
    letI := specResidueFieldAlgebra R (genericPoint (Spec R))
    CommRingCat.ofHom (algebraMap R ((Spec R).residueField (genericPoint (Spec R)))) =
      CommRingCat.ofHom (algebraMap R (Spec R).functionField) ≫
        (Spec R).residue (genericPoint (Spec R)) := by
  change (Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation (genericPoint (Spec R)) = _
  change (Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial ≫
        (Spec R).residue (genericPoint (Spec R)) = _
  rw [← Category.assoc]
  congr 1

/-- **Part of Step D of Stacks Tag 0559.** For a domain `R`, the residue field of `Spec R` at
the generic point is a field of fractions of `R`. -/
theorem isFractionRing_specResidueField_genericPoint (R : CommRingCat.{u}) [IsDomain R] :
    letI := specResidueFieldAlgebra R (genericPoint (Spec R))
    IsFractionRing R ((Spec R).residueField (genericPoint (Spec R))) := by
  let _ := specResidueFieldAlgebra R (genericPoint (Spec R))
  have hiso := isIso_residue_genericPoint (Spec R)
  let ε : (Spec R).functionField ≃+* (Spec R).residueField (genericPoint (Spec R)) :=
    (asIso ((Spec R).residue (genericPoint (Spec R)))).commRingCatIsoToRingEquiv
  have hcomm : ∀ r : R, ε (algebraMap R (Spec R).functionField r) =
      algebraMap R ((Spec R).residueField (genericPoint (Spec R))) r := fun r =>
    (congrArg (fun φ : R ⟶ _ => φ.hom r) (specResidueFieldAlgebra_eq R)).symm
  exact IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofRingEquiv (f := ε) hcomm)

/-- `AlgebraicGeometry.isFractionRing_specResidueField_genericPoint` at a point presented as the
generic point, which is the form its consumers meet. -/
theorem isFractionRing_specResidueField (R : CommRingCat.{u}) [IsDomain R] (s : Spec R)
    (hs : s = genericPoint (Spec R)) :
    letI := specResidueFieldAlgebra R s
    IsFractionRing R ((Spec R).residueField s) := by
  subst hs
  exact isFractionRing_specResidueField_genericPoint R

/-- An injective ring homomorphism between domains carries the generic point of the spectrum of
its target to the generic point of the spectrum of its source. -/
theorem map_genericPoint_Spec_map {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S] (φ : R ⟶ S)
    (hφ : Function.Injective φ.hom) :
    (Spec.map φ) (genericPoint (Spec S)) = genericPoint (Spec R) := by
  rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
  change PrimeSpectrum.comap φ.hom (⊥ : PrimeSpectrum S) = (⊥ : PrimeSpectrum R)
  exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective φ.hom hφ)


end AlgebraicGeometry

#print axioms AlgebraicGeometry.isIso_residue_genericPoint
#print axioms AlgebraicGeometry.specResidueFieldAlgebra
#print axioms AlgebraicGeometry.specResidueFieldAlgebra_eq
#print axioms AlgebraicGeometry.isFractionRing_specResidueField_genericPoint
#print axioms AlgebraicGeometry.isFractionRing_specResidueField
#print axioms AlgebraicGeometry.map_genericPoint_Spec_map
