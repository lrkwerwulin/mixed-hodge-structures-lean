import CodexAIGCStacksReesGrading
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Noetherian

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/Basic.lean
SHA-256 377dc5eb91ce801109c73593650c9eaef3326a995c66806de79fc4bcadc681b5
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/Proper.lean
SHA-256 91b019bd64630902de64f3533736ff3a7f1c40834ee2293e7ffc52890e173f29
-/


noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace CodexAIGC.Stacks.Blowup

section

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The blowup of the affine scheme `Spec R` in the ideal `I`: the homogeneous spectrum of the
Rees algebra `⨁_{n ≥ 0} Iⁿ`, graded as in `Stacks.Blowup.reesGrading`. -/
def blowUpSpec : Scheme.{u} := Proj (reesGrading I)

/-- The degree-zero part of the Rees algebra is an `R`-algebra, compatibly with the Rees algebra
itself. -/
instance instIsScalarTowerReesGradingZero :
    IsScalarTower R (reesGrading I 0) (reesAlgebra I) :=
  ⟨fun x y z ↦ by
    change ((x • y : reesGrading I 0) : reesAlgebra I) * z = _
    rw [Submodule.coe_smul]
    exact smul_mul_assoc x _ z⟩

/-- When `R` is Noetherian the Rees algebra is of finite type over the degree-zero part of its
grading. -/
instance instFiniteTypeReesGradingZero [IsNoetherianRing R] :
    Algebra.FiniteType (reesGrading I 0) (reesAlgebra I) :=
  Algebra.FiniteType.of_restrictScalars_finiteType R _ _

/-- The degree-zero identification, viewed in the category of commutative rings. -/
abbrev reesGradingZeroIso : CommRingCat.of R ≅ CommRingCat.of ↥(reesGrading I 0) :=
  RingEquiv.toCommRingCatIso (R := R) (S := ↥(reesGrading I 0)) (reesGradingZeroEquiv I)

/-- The structure morphism of the blowup of `Spec R` in `I`. It is `Proj.toSpecZero` followed by
`Spec` of the identification of the degree-zero part of the Rees algebra with `R`. -/
def toSpec : blowUpSpec I ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (reesGrading I) ≫
    Spec.map (reesGradingZeroIso I).hom

/-- The blowup of `Spec R` in `I` is canonically a scheme over `Spec R`. -/
instance over : (blowUpSpec I).CanonicallyOver (Spec (CommRingCat.of R)) where
  hom := toSpec I

/-- `Spec` of the identification of `R` with the degree-zero part of the Rees algebra is an
isomorphism. -/
instance instIsIsoSpecMapReesGradingZeroEquiv :
    IsIso (Spec.map (reesGradingZeroIso I).hom) :=
  inferInstance

/-- **The blowup of an affine scheme is separated over its base.** No finiteness hypothesis is
needed: `Proj 𝒜 ⟶ Spec 𝒜₀` is separated for every grading. -/
instance instIsSeparatedToSpec : IsSeparated (toSpec I) := by
  change IsSeparated (Proj.toSpecZero (reesGrading I) ≫
    Spec.map (reesGradingZeroIso I).hom)
  rw [MorphismProperty.cancel_right_of_respectsIso (P := @IsSeparated)]
  infer_instance

/-- **The blowup of a Noetherian affine scheme is proper over its base.** -/
instance instIsProperToSpec [IsNoetherianRing R] : IsProper (toSpec I) := by
  change IsProper (Proj.toSpecZero (reesGrading I) ≫
    Spec.map (reesGradingZeroIso I).hom)
  rw [MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)]
  infer_instance

/-- The blowup of a Noetherian affine scheme is quasi-compact. -/
instance [IsNoetherianRing R] : CompactSpace (blowUpSpec I) :=
  QuasiCompact.compactSpace_of_compactSpace (toSpec I)

end

section Affine

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The Rees algebra of a finitely generated ideal is of finite type over the base ring. This is
`reesAlgebra.fg` read through `Subalgebra.fg_top`, and it is what replaces the Noetherian
hypothesis of `Stacks.Blowup.instFiniteTypeReesGradingZero`. -/
theorem finiteType_reesAlgebra_of_fg (hI : I.FG) : Algebra.FiniteType R (reesAlgebra I) :=
  ⟨(reesAlgebra I).fg_top.mpr (reesAlgebra.fg hI)⟩

/-- The Rees algebra of a finitely generated ideal is of finite type over the degree-zero part of
its grading, which is the hypothesis of `AlgebraicGeometry.Proj.instIsProper`. -/
theorem finiteType_reesGradingZero_of_fg (hI : I.FG) :
    Algebra.FiniteType (reesGrading I 0) (reesAlgebra I) :=
  have := finiteType_reesAlgebra_of_fg I hI
  Algebra.FiniteType.of_restrictScalars_finiteType R _ _

/-- **The blowup of an affine scheme in a finitely generated ideal is proper over its base.** No
Noetherian hypothesis is needed: finite generation of `I` already makes the Rees algebra of
finite type, and `Proj 𝒜 ⟶ Spec 𝒜₀` is proper for every grading of a finite-type algebra. -/
theorem isProper_toSpec_of_fg (hI : I.FG) : IsProper (toSpec I) := by
  have := finiteType_reesGradingZero_of_fg I hI
  change IsProper (Proj.toSpecZero (reesGrading I) ≫
    Spec.map (reesGradingZeroIso I).hom)
  rw [MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)]
  infer_instance

/-- **The blowup of an affine scheme in a finitely generated ideal is quasi-compact.** -/
theorem compactSpace_of_fg (hI : I.FG) : CompactSpace (blowUpSpec I) :=
  have := isProper_toSpec_of_fg I hI
  QuasiCompact.compactSpace_of_compactSpace (toSpec I)

end Affine

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.blowUpSpec
#print axioms CodexAIGC.Stacks.Blowup.toSpec
#print axioms CodexAIGC.Stacks.Blowup.isProper_toSpec_of_fg
