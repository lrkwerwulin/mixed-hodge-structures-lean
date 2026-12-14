import CodexAIGCStacksProjPolyChart
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Ideal

/- SPDX-License-Identifier: Apache-2.0
The standard-cover and smoothness arguments adapt AxiomMath/Stacks,
commit c496df0d9beea9deaeabcea8492605f9a0a2313b, ProjPolyChart/{Cover,Smooth}.lean.
The properness argument uses the degree-zero base comparison from
Constructions/ProjectiveSpaceProper.lean at the same commit.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite

namespace CodexAIGC.ProjectiveSchemeGeometry

open CodexAIGC.StacksProjPolyChart

universe u
variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

def degreeZeroEquiv : R ≃+* polyGrading R n 0 :=
  RingEquiv.ofBijective (algebraMap R (polyGrading R n 0))
    ⟨fun _ _ h => MvPolynomial.C_injective (Fin (n+1)) R (congrArg Subtype.val h),
      exists_algebraMap_eq R n⟩

def structureMap : Proj (polyGrading R n) ⟶ Spec (.of R) :=
  Proj.toSpecZero (polyGrading R n) ≫ (Scheme.Spec.mapIso (degreeZeroEquiv R n).toCommRingCatIso.op).hom

theorem structureMap_isProper : IsProper (structureMap R n) := by
  let A := MvPolynomial (Fin (n+1)) R
  let A₀ := polyGrading R n 0
  letI : IsScalarTower R A₀ A := IsScalarTower.of_algebraMap_eq (R := R) (S := A₀) (A := A) fun _ => rfl
  letI : Algebra.FiniteType A₀ A := Algebra.FiniteType.of_restrictScalars_finiteType R A₀ A
  exact MorphismProperty.comp_mem @IsProper (Proj.toSpecZero (polyGrading R n))
    (Scheme.Spec.mapIso (degreeZeroEquiv R n).toCommRingCatIso.op).hom inferInstance inferInstance

theorem irrelevant_le_variables : (HomogeneousIdeal.irrelevant (polyGrading R n)).toIdeal ≤
    Ideal.span (Set.range (MvPolynomial.X : Fin (n+1) → MvPolynomial (Fin (n+1)) R)) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).2
  intro m hm p hp
  have hf : p.IsHomogeneous m := (MvPolynomial.mem_homogeneousSubmodule m p).1 hp
  have h : ∀ d ∈ p.support, 1 ≤ d.degree := by
    intro d hd
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, hf (MvPolynomial.mem_support_iff.mp hd)]
    exact hm
  change p ∈ MvPolynomial.idealOfVars (Fin (n+1)) R
  simpa only [pow_one] using (MvPolynomial.mem_pow_idealOfVars_iff 1 p).2 h

def affineCover : (Proj (polyGrading R n)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (polyGrading R n) MvPolynomial.X
    (X_mem_one R n) (fun _ => Nat.one_pos) (irrelevant_le_variables R n)

theorem awayι_over (i : Fin (n+1)) :
    Proj.awayι (polyGrading R n) (MvPolynomial.X i) (X_mem_one R n i) Nat.one_pos ≫ structureMap R n =
      Spec.map (CommRingCat.ofHom (coeffToAway R n i)) := by
  rw [structureMap, Proj.awayι_toSpecZero_assoc]
  change Spec.map (CommRingCat.ofHom (fromZeroRingHom (polyGrading R n) (Submonoid.powers (MvPolynomial.X i)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (polyGrading R n 0))) = _
  rw [← Spec.map_comp]
  rfl

theorem coeffToAway_smooth (i : Fin (n+1)) : RingHom.Smooth (coeffToAway R n i) := by
  have h : (chartHom R n i).comp MvPolynomial.C = coeffToAway R n i :=
    RingHom.ext (chartHom_C R n i)
  rw [← h]
  refine RingHom.Smooth.comp ?_ (RingHom.Smooth.of_bijective
    ⟨chartHom_injective R n i, chartHom_surjective R n i⟩)
  rw [← MvPolynomial.algebraMap_eq R {j : Fin (n+1) // j ≠ i}]
  exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩

theorem structureMap_smooth : Smooth (structureMap R n) := by
  have h (i : Fin (n+1)) : Smooth (Proj.awayι (polyGrading R n) (MvPolynomial.X i)
      (X_mem_one R n i) Nat.one_pos ≫ structureMap R n) := by
    rw [awayι_over]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (coeffToAway_smooth R n i)
  exact IsZariskiLocalAtSource.of_openCover (affineCover R n).openCover h

def coordinateIndex (i : Fin (n+1)) : Fin n ≃ {j : Fin (n+1) // j ≠ i} :=
  Equiv.ofBijective (fun j => ⟨i.succAbove j, Fin.succAbove_ne i j⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h), fun j => by
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq j.property
      exact ⟨k, Subtype.ext hk⟩⟩

def chartRingEquiv (i : Fin (n+1)) : MvPolynomial (Fin n) R ≃+*
    Away (polyGrading R n) (MvPolynomial.X i) :=
  (MvPolynomial.renameEquiv R (coordinateIndex n i)).toRingEquiv.trans (chartEquiv R n i)

@[simp] theorem chartRingEquiv_C (i : Fin (n+1)) (r : R) :
    chartRingEquiv R n i (MvPolynomial.C r) = coeffToAway R n i r := by
  simp [chartRingEquiv, chartHom_C]

@[simp] theorem chartRingEquiv_X (i : Fin (n+1)) (j : Fin n) :
    chartRingEquiv R n i (MvPolynomial.X j) = chartCoord R n i (coordinateIndex n i j) := by
  simp [chartRingEquiv, chartHom_X]

end CodexAIGC.ProjectiveSchemeGeometry
