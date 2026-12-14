import CodexAIGCStacksNormalRingCore431
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
SPDX-License-Identifier: Apache-2.0

The actual fixed-c496 normal-scheme definition and its local/affine criteria,
open-subscheme, open-immersion, open-cover, reducedness and spectrum proofs.
The original Scheme and stalk carriers are preserved. The only mathematical
API adaptation in the copied proofs is native431 List.TFAE.out indexing0/2
for the original first/third propositions; the full four-entry list is kept.
No Noetherian hypothesis, geometric-integrality conclusion or existence
statement is assumed. No normal decomposition or057J completion is claimed.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

class IsNormal (X : Scheme.{u}) : Prop where
  /-- Every local ring of a normal scheme is a domain. -/
  stalk_isDomain (x : X) : IsDomain (X.presheaf.stalk x)
  /-- Every local ring of a normal scheme is normal. -/
  stalk_normal (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x)

attribute [instance] IsNormal.stalk_isDomain

/-- A scheme is normal exactly when each stalk of its structure sheaf admits a domain structure
with respect to which it is normal. -/
theorem isNormal_iff_stalk_normal (X : Scheme.{u}) :
    IsNormal X ↔
      ∀ x : X, ∃ _h : IsDomain (X.presheaf.stalk x),
        IsIntegrallyClosed (X.presheaf.stalk x) :=
  ⟨fun hX x ↦ ⟨hX.stalk_isDomain x, hX.stalk_normal x⟩,
    fun hX ↦ ⟨fun x ↦ (hX x).choose, fun x ↦ (hX x).choose_spec⟩⟩

/-- Being a normal domain transports along a ring isomorphism. -/
private theorem normal_of_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : ∃ _ : IsDomain R, IsIntegrallyClosed R) :
    ∃ _ : IsDomain S, IsIntegrallyClosed S := by
  obtain ⟨_, _⟩ := h
  have : IsDomain S := Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance, .of_equiv e⟩

/-- The stalk at the point of an affine open corresponding to a prime ideal of its section ring is
the localization at that prime. -/
private theorem nonempty_localization_equiv_stalk {X : Scheme.{u}} (U : X.affineOpens)
    (y : PrimeSpectrum Γ(X, U)) (x : X) (hx : U.2.fromSpec y = x) :
    Nonempty (Localization.AtPrime y.asIdeal ≃+* X.presheaf.stalk x) := by
  subst hx
  let x' : U.1 := ⟨U.2.fromSpec y, (U.2.isoSpec.inv y).2⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk x') :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf x'
  have : IsLocalization.AtPrime (X.presheaf.stalk x') y.asIdeal :=
    U.2.isLocalization_stalk' y x'.2
  exact ⟨(IsLocalization.algEquiv y.asIdeal.primeCompl _ _).toRingEquiv⟩

/-- Normality of the section ring of an affine open gives normality of the stalk at each of its
points. -/
private theorem normalStalk_of_normalAffineSections {X : Scheme.{u}}
    (U : X.affineOpens) (x : U.1)
    (hU : IsNormalRing Γ(X, U)) :
    ∃ _h : IsDomain (X.presheaf.stalk x),
      IsIntegrallyClosed (X.presheaf.stalk x) := by
  let y := U.2.primeIdealOf x
  have : y.asIdeal.IsPrime := y.isPrime
  obtain ⟨e⟩ := nonempty_localization_equiv_stalk U y x (U.2.fromSpec_primeIdealOf x)
  exact normal_of_equiv e ⟨(hU y.asIdeal).1, (hU y.asIdeal).2⟩

/-- A normal scheme has normal section ring on every affine open. -/
private theorem normalAffineSections_of_normal {X : Scheme.{u}}
    (hX : IsNormal X) (U : X.affineOpens) :
    IsNormalRing Γ(X, U) := by
  rw [isNormalRing_iff]
  intro p hp
  obtain ⟨e⟩ := nonempty_localization_equiv_stalk U ⟨p, hp⟩ _ rfl
  obtain ⟨hd, hc⟩ := normal_of_equiv e.symm ⟨hX.stalk_isDomain _, hX.stalk_normal _⟩
  exact ⟨hd, hc⟩

/-- Every open subscheme of a normal scheme is normal. -/
private theorem isNormal_open_of_isNormal {X : Scheme.{u}}
    (hX : IsNormal X) (U : X.Opens) :
    IsNormal U.toScheme :=
  (isNormal_iff_stalk_normal _).2 fun x => normal_of_equiv
    (U.stalkIso x).commRingCatIsoToRingEquiv.symm ⟨hX.stalk_isDomain x.1, hX.stalk_normal x.1⟩

/-- **Stacks Project, Tag 033J.** Normality of a scheme is equivalent to normality of the
section ring on every affine open, on one affine open covering, or to the existence of an
open covering by normal open subschemes. -/
theorem isNormal_tfae (X : Scheme.{u}) :
    List.TFAE [
      IsNormal X,
      ∀ U : X.affineOpens, IsNormalRing Γ(X, U),
      ∃ (I : Type u) (U : I → X.affineOpens),
        IsOpenCover (fun i ↦ (U i : X.Opens)) ∧
          ∀ i, IsNormalRing Γ(X, U i),
      ∃ (I : Type u) (U : I → X.Opens),
        IsOpenCover U ∧ ∀ i, IsNormal (U i).toScheme] := by
  classical
  tfae_have 1 → 2 := normalAffineSections_of_normal
  tfae_have 2 → 3 := fun hX => ⟨X.affineOpens, id, .mk (iSup_affineOpens_eq_top X), hX⟩
  tfae_have 3 → 1 := by
    rintro ⟨I, U, hU, hN⟩
    refine (isNormal_iff_stalk_normal X).2 fun x => ?_
    obtain ⟨i, hxi⟩ := hU.exists_mem x
    exact normalStalk_of_normalAffineSections (U i) ⟨x, hxi⟩ (hN i)
  tfae_have 1 → 4 := fun hX =>
    ⟨PUnit, fun _ => ⊤, .mk (by simp), fun _ => isNormal_open_of_isNormal hX ⊤⟩
  tfae_have 4 → 1 := by
    rintro ⟨I, U, hU, hN⟩
    refine (isNormal_iff_stalk_normal X).2 fun x => ?_
    obtain ⟨i, hxi⟩ := hU.exists_mem x
    let xi : U i := ⟨x, hxi⟩
    exact normal_of_equiv ((U i).stalkIso xi).commRingCatIsoToRingEquiv
      ((isNormal_iff_stalk_normal _).mp (hN i) xi)
  tfae_finish

/-- **Stacks Project, Tag 033J.** Every open subscheme of a normal scheme is normal. -/
instance isNormal_open {X : Scheme.{u}} [IsNormal X]
    (U : X.Opens) : IsNormal U.toScheme :=
  isNormal_open_of_isNormal (inferInstance : IsNormal X) U

/-- A normal scheme is reduced. -/
instance isReduced_of_isNormal (X : Scheme.{u}) [IsNormal X] : IsReduced X :=
  isReduced_of_isReduced_stalk X

/-- **Stacks Project, Tag 033L.** An integral scheme is normal if and only if the ring of
sections on every nonempty affine open is a normal domain. -/
theorem isNormal_iff_forall_affineOpen_normal (X : Scheme.{u}) [IsIntegral X] :
    IsNormal X ↔
      ∀ U : X.affineOpens, ∀ _hU : Nonempty U.1,
        letI : IsDomain Γ(X, U.1) := IsIntegral.component_integral U.1
        IsIntegrallyClosed Γ(X, U.1) := by
  rw [isNormal_iff_stalk_normal]
  constructor
  · intro hX U hU
    apply IsIntegrallyClosed.of_localization_maximal
    intro P hP hPmax
    obtain ⟨e⟩ := nonempty_localization_equiv_stalk U ⟨P, hPmax.isPrime⟩ _ rfl
    obtain ⟨_, _⟩ := normal_of_equiv e.symm (hX _)
    assumption
  · intro hX x
    let U : X.affineOpens :=
      ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange,
        isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx x))⟩
    let xU : U.1 := ⟨x, X.affineCover.covers x⟩
    let y := U.2.primeIdealOf xU
    have : Nonempty U.1 := ⟨xU⟩
    have : IsIntegrallyClosed Γ(X, U.1) := hX U ⟨xU⟩
    have : y.asIdeal.IsPrime := y.isPrime
    obtain ⟨e⟩ := nonempty_localization_equiv_stalk U y x (U.2.fromSpec_primeIdealOf xU)
    have : IsDomain (Localization.AtPrime y.asIdeal) :=
      IsLocalization.isDomain_localization y.asIdeal.primeCompl_le_nonZeroDivisors
    exact normal_of_equiv e ⟨inferInstance,
      isIntegrallyClosed_of_isLocalization _ y.asIdeal.primeCompl
        y.asIdeal.primeCompl_le_nonZeroDivisors⟩

theorem isNormal_of_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (h𝒰 : ∀ i, IsNormal (𝒰.X i)) : IsNormal X := by
  refine (isNormal_iff_stalk_normal X).2 fun x => ?_
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  exact normal_of_equiv (asIso ((𝒰.f i).stalkMap y)).commRingCatIsoToRingEquiv.symm
    ((isNormal_iff_stalk_normal (𝒰.X i)).mp (h𝒰 i) y)

theorem isNormal_of_isOpenImmersion {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    [IsNormal Y] : IsNormal X := by
  refine (isNormal_iff_stalk_normal X).2 fun x ↦ ?_
  let e := (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv
  have : IsDomain (Y.presheaf.stalk (j x)) := IsNormal.stalk_isDomain (j x)
  have : IsIntegrallyClosed (Y.presheaf.stalk (j x)) := IsNormal.stalk_normal (j x)
  have : IsDomain (X.presheaf.stalk x) :=
    Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  exact ⟨inferInstance, id (IsIntegrallyClosed.of_equiv e)⟩

theorem isNormal_spec_of_isNormalRing {R : Type u} [CommRing R] (hR : IsNormalRing R) :
    IsNormal (Spec (.of R)) := by
  have h : IsNormal (Spec (CommRingCat.of R)) ↔
      ∃ (I : Type u) (U : I → (Spec (CommRingCat.of R)).affineOpens),
        IsOpenCover (fun i ↦ (U i : (Spec (CommRingCat.of R)).Opens)) ∧
          ∀ i, IsNormalRing Γ(Spec (CommRingCat.of R), U i) :=
    (isNormal_tfae _).out 0 2
  refine h.mpr ⟨PUnit, fun _ ↦ ⟨⊤, isAffineOpen_top _⟩, IsOpenCover.mk (by simp), fun _ ↦ ?_⟩
  exact IsNormalRing.congr
    (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv hR

theorem isNormal_spec_of_isIntegrallyClosed (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : IsNormal (Spec (.of R)) :=
  isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed R)

/-- Normality transports across an actual scheme isomorphism via the real
open-immersion stalk isomorphisms. -/
theorem isNormal_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) [IsNormal Y] : IsNormal X :=
  isNormal_of_isOpenImmersion e.hom

end AlgebraicGeometry

#print axioms AlgebraicGeometry.IsNormal
#print axioms AlgebraicGeometry.isNormal_iff_stalk_normal
#print axioms AlgebraicGeometry.isNormal_tfae
#print axioms AlgebraicGeometry.isNormal_open
#print axioms AlgebraicGeometry.isReduced_of_isNormal
#print axioms AlgebraicGeometry.isNormal_iff_forall_affineOpen_normal
#print axioms AlgebraicGeometry.isNormal_of_openCover
#print axioms AlgebraicGeometry.isNormal_of_isOpenImmersion
#print axioms AlgebraicGeometry.isNormal_spec_of_isNormalRing
#print axioms AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed
#print axioms AlgebraicGeometry.isNormal_of_iso
