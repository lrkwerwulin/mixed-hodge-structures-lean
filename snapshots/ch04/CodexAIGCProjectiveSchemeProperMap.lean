import CodexAIGCProjectiveSchemePoints
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Jacobson.Ring

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace CodexAIGC.ProjectiveSchemePoints

open CodexAIGC.ProjectiveSchemeGeometry

variable {n : ℕ}

private def commonPoint (n : ℕ) : Spec (.of ℂ) ⟶ polynomialProj n :=
  pointOnChart (fun _ : Fin (n+1) => 1) 0 one_ne_zero

private theorem commonPoint_chart (i : Fin (n+1)) : commonPoint n =
    Spec.map (CommRingCat.ofHom (evaluate (fun _ : Fin n => 1))) ≫ affineι i := by
  rw [commonPoint, pointOnChart_indep (fun _ : Fin (n+1) => (1 : ℂ)) 0 i one_ne_zero one_ne_zero]
  simpa only [div_one] using pointOnChart_coordinates (fun _ : Fin (n+1) => (1 : ℂ)) i one_ne_zero

private theorem commonPoint_over (n : ℕ) : commonPoint n ≫ structureMap ℂ n = 𝟙 _ :=
  pointOnChart_over (fun _ : Fin (n+1) => (1 : ℂ)) 0 one_ne_zero

private theorem hom_ext_affine {Y : Scheme} {f g : polynomialProj n ⟶ Y}
    (h : ∀ i : Fin (n+1), affineι i ≫ f = affineι i ≫ g) : f = g := by
  let U := (affineCover ℂ n).openCover
  apply U.hom_ext
  intro i
  let j : Fin (n+1) := i
  apply (cancel_epi (chartSpecIso j).inv).1
  rw [← Category.assoc, ← Category.assoc]
  exact h j

private theorem factor_through_coefficients (f : polynomialProj n ⟶ Spec (.of ℂ)) :
    ∃ σ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ,
      f = structureMap ℂ n ≫ Spec.map σ ∧ commonPoint n ≫ f = Spec.map σ := by
  obtain ⟨σ, hσ⟩ := Spec.map_surjective (commonPoint n ≫ f)
  refine ⟨σ, hom_ext_affine ?_, hσ.symm⟩
  intro i
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (affineι i ≫ f)
  let z : Fin n → ℂ := fun _ => 1
  have hmap : Spec.map σ = Spec.map (CommRingCat.ofHom ((evaluate z).comp φ.hom)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change Spec.map σ = Spec.map (CommRingCat.ofHom (evaluate z)) ≫ Spec.map φ
    rw [hσ, commonPoint_chart i, Category.assoc, hφ]
  have hRing : σ.hom = (evaluate z).comp φ.hom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hmap)
  have hφRing : φ.hom = (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ).comp σ.hom := by
    apply RingHom.ext
    intro r
    change φ.hom r = MvPolynomial.C (σ.hom r)
    by_cases hr : r = 0
    · simp [hr]
    obtain ⟨b, _, hb⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced.1
      ((isUnit_iff_ne_zero.2 hr).map φ.hom))
    have hs := DFunLike.congr_fun hRing r
    change σ.hom r = evaluate z (φ.hom r) at hs
    rw [hb, evaluate_C] at hs
    rw [hb, hs]
  have hSpec : Spec.map φ =
      Spec.map (CommRingCat.ofHom ((MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ).comp σ.hom)) := by
    change Spec.map (CommRingCat.ofHom φ.hom) = _
    rw [hφRing]
  rw [← hφ, ← Category.assoc, affineι_over, hSpec, CommRingCat.ofHom_comp, Spec.map_comp] <;> rfl

/-- Any locally finite-type map from the underlying polynomial projective
scheme to `Spec ℂ` is proper, including maps with a different coefficient map. -/
theorem isProper_of_locallyOfFiniteType (f : polynomialProj n ⟶ Spec (.of ℂ))
    (hf : LocallyOfFiniteType f) : IsProper f := by
  obtain ⟨σ, hfactor, hpoint⟩ := factor_through_coefficients f
  letI : LocallyOfFiniteType f := hf
  letI : IsProper (structureMap ℂ n) := structureMap_isProper ℂ n
  letI : IsClosedImmersion (commonPoint n ≫ structureMap ℂ n) := by
    rw [commonPoint_over]
    infer_instance
  letI : IsClosedImmersion (commonPoint n) :=
    IsClosedImmersion.of_comp (commonPoint n) (structureMap ℂ n)
  have hFiniteType : LocallyOfFiniteType (Spec.map σ) := by
    rw [← hpoint]
    infer_instance
  have hs : σ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hFiniteType
  have hFinite : σ.hom.Finite :=
    RingHom.finite_of_algHom_finiteType_of_isJacobsonRing σ.hom (RingHom.id ℂ) (by simpa using hs)
  letI : IsFinite (Spec.map σ) := (IsFinite.SpecMap_iff σ).2 hFinite
  rw [hfactor]
  infer_instance

end CodexAIGC.ProjectiveSchemePoints
