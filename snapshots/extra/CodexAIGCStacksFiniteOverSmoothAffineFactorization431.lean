import CodexAIGCStacksQuasiFiniteAffineSpaceResidue431
import CodexAIGCStacksFibreDimensionAffine431
import CodexAIGCStacksFiniteOverSmoothResidueTransport431
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.ResidueField

/-!
SPDX-License-Identifier: Apache-2.0

Unfrozen source-only candidate for the complete affine-space factorization
half of fixed-c496 Stacks052E. The original local fibre dimension, actual
point/asFiber, original affine charts, commuting square, isolated fibre point,
smooth relative dimension and actual purely transcendental residue-field map
are all retained. No factorization or pure-transcendence conclusion is an input.

The existing431/CO18 actual-field and polynomial-coordinate producers are
reused. The original isolated-point definition is copied literally; all Spec
residue comparisons are actual native stalk/localRingHom maps. The original
change-of-fields compatibility is explicitly inverted to match the selected
CO18 transport API. This is a source draft: its selected parents, independent
review and Lean/kernel acceptance are still separate and are not claimed here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TopologicalSpace
open CodexAIGC.Stacks.Flatness
universe u

namespace CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431

def IsIsolatedPoint {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  IsOpen ({x} : Set X)

/-- A point is isolated exactly when the singleton it spans is open; this unfolds
`IsIsolatedPoint`. -/
theorem isIsolatedPoint_iff {X : Type*} [TopologicalSpace X] (x : X) :
    IsIsolatedPoint x ↔ IsOpen ({x} : Set X) := Iff.rfl

private theorem isPrime_map_away_and_comap_eq {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    {a : R} (ha : a ∉ p) :
    (p.map (algebraMap R (Localization.Away a))).IsPrime ∧
      (p.map (algebraMap R (Localization.Away a))).comap (algebraMap R (Localization.Away a)) =
        p := by
  have h : Disjoint (Submonoid.powers a : Set R) (p : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ h
    exact ha (Ideal.IsPrime.mem_of_pow_mem ‹_› j h)
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) _ p ‹_› h,
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) _ ‹_› h⟩


theorem residueFieldMap_specMap {R S : CommRingCat.{u}} (φ : R ⟶ S) (q : PrimeSpectrum S) :
    (Spec.map φ).residueFieldMap q =
      (Scheme.Spec.residueFieldIso R (PrimeSpectrum.comap φ.hom q)).hom ≫
        CommRingCat.ofHom
          (Ideal.ResidueField.map (PrimeSpectrum.comap φ.hom q).asIdeal q.asIdeal φ.hom rfl) ≫
        (Scheme.Spec.residueFieldIso S q).inv := by
  let : IsLocalRing ((Spec S).presheaf.stalk q) := (Spec S).toLocallyRingedSpace.isLocalRing q
  let : IsLocalRing ((Spec R).presheaf.stalk ((Spec.map φ).base q)) :=
    (Spec R).toLocallyRingedSpace.isLocalRing _
  apply CommRingCat.hom_ext
  ext z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  change IsLocalRing.residue _ ((Spec.map φ).stalkMap q w) =
    IsLocalRing.residue _ ((Spec.stalkIso S q).inv.hom
      (Localization.localRingHom (PrimeSpectrum.comap φ.hom q).asIdeal q.asIdeal φ.hom rfl
        ((Spec.stalkIso R (PrimeSpectrum.comap φ.hom q)).hom.hom w)))
  exact congrArg (IsLocalRing.residue _) (Scheme.localRingHom_comp_stalkIso_apply φ q w).symm

/-- The elementwise form of `AlgebraicGeometry.residueFieldMap_specMap`: the canonical
isomorphisms of `Scheme.Spec.residueFieldIso` intertwine the residue field map of `Spec φ` with
`Ideal.ResidueField.map`. -/
theorem residueFieldMap_specMap_apply {R S : CommRingCat.{u}} (φ : R ⟶ S) (q : PrimeSpectrum S)
    (z : (Spec R).residueField ((Spec.map φ).base q)) :
    (Scheme.Spec.residueFieldIso S q).hom ((Spec.map φ).residueFieldMap q z) =
      Ideal.ResidueField.map (PrimeSpectrum.comap φ.hom q).asIdeal q.asIdeal φ.hom rfl
        ((Scheme.Spec.residueFieldIso R (PrimeSpectrum.comap φ.hom q)).hom z) := by
  have h : (Spec.map φ).residueFieldMap q z =
      (Scheme.Spec.residueFieldIso S q).inv
        (Ideal.ResidueField.map (PrimeSpectrum.comap φ.hom q).asIdeal q.asIdeal φ.hom rfl
          ((Scheme.Spec.residueFieldIso R (PrimeSpectrum.comap φ.hom q)).hom z)) :=
    congrArg (fun m : _ ⟶ _ => CommRingCat.Hom.hom m z) (residueFieldMap_specMap φ q)
  rw [h]
  exact (Scheme.Spec.residueFieldIso S q).inv_hom_id_apply _

/-- `AlgebraicGeometry.residueFieldMap_specMap_apply` with the point of `Spec R` and the prime
below presented separately, as they are at a call site: `𝔭` is any prime contracting from `𝔮`,
and the point of `Spec R` below `𝔮` is identified with it by `hpt`. -/
theorem residueFieldMap_specMap_apply_of_eq {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (p : PrimeSpectrum R) (q : PrimeSpectrum S) (hp : p.asIdeal = q.asIdeal.comap φ.hom)
    (hpt : (Spec.map φ).base q = p) (z : (Spec R).residueField p) :
    (Scheme.Spec.residueFieldIso S q).hom
        ((Spec.map φ).residueFieldMap q (((Spec R).residueFieldCongr hpt).inv z)) =
      Ideal.ResidueField.map p.asIdeal q.asIdeal φ.hom hp
        ((Scheme.Spec.residueFieldIso R p).hom z) := by
  obtain rfl : p = PrimeSpectrum.comap φ.hom q := PrimeSpectrum.ext hp
  exact residueFieldMap_specMap_apply φ q z


theorem smoothOfRelativeDimension_comp_zero {X Y Z : Scheme.{u}} (n : ℕ)
    (f : X ⟶ Y) (g : Y ⟶ Z) [SmoothOfRelativeDimension n f]
    [SmoothOfRelativeDimension 0 g] :
    SmoothOfRelativeDimension n (f ≫ g) :=
  inferInstanceAs (SmoothOfRelativeDimension (n + 0) (f ≫ g))


theorem residueFieldCongr_hom_residueFieldMap {X Y : Scheme.{u}} (g : X ⟶ Y) {x₁ x₂ : X}
    (e : x₁ = x₂) {y : Y} (h₁ : g x₁ = y) (h₂ : g x₂ = y) (w : Y.residueField y) :
    (X.residueFieldCongr e).hom (g.residueFieldMap x₁ ((Y.residueFieldCongr h₁).inv w)) =
      g.residueFieldMap x₂ ((Y.residueFieldCongr h₂).inv w) := by
  subst e
  rw [Scheme.residueFieldCongr_refl]
  rfl

/-- Affine `n`-space over a basic open `D(a)` of an affine open `U ⊆ S` is smooth of relative
dimension `n` over `S`. -/
theorem smoothOfRelativeDimension_specMap_away_C_comp_fromSpec {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) (a : Γ(S, U)) (n : ℕ) :
    SmoothOfRelativeDimension n
      (Spec.map ((CommRingCat.ofHom (algebraMap Γ(S, U) (Localization.Away a)) :
          Γ(S, U) ⟶ CommRingCat.of (Localization.Away a)) ≫
        CommRingCat.ofHom (C : Localization.Away a →+* MvPolynomial (Fin n) _)) ≫
          hU.fromSpec) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : SmoothOfRelativeDimension 0
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) (Localization.Away a)) :
        Γ(S, U) ⟶ CommRingCat.of (Localization.Away a)) ≫ hU.fromSpec) := inferInstance
  have := CodexAIGC.Stacks.Flatness.smoothOfRelativeDimension_SpecMap_C (CommRingCat.of (Localization.Away a)) n
  have := smoothOfRelativeDimension_comp_zero n
    (Spec.map (CommRingCat.ofHom (C : Localization.Away a →+* MvPolynomial (Fin n) _)))
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) (Localization.Away a)) :
      Γ(S, U) ⟶ CommRingCat.of (Localization.Away a)) ≫ hU.fromSpec)
  rwa [← Category.assoc, ← Spec.map_comp] at this

/-- A factorisation `φ ≫ Φ = f.appLE U V hVU ≫ β` of ring maps over affine opens `U` and `V`
gives the corresponding commuting square of schemes. -/
theorem specMap_fromSpec_comp_eq_of_comp_eq {X S : Scheme.{u}} (f : X ⟶ S) {U : S.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    {A B : CommRingCat.{u}} (φ : Γ(S, U) ⟶ A) (Φ : A ⟶ B) (β : Γ(X, V) ⟶ B)
    (h : φ ≫ Φ = f.appLE U V hVU ≫ β) :
    (Spec.map β ≫ hV.fromSpec) ≫ f = Spec.map Φ ≫ Spec.map φ ≫ hU.fromSpec :=
  calc (Spec.map β ≫ hV.fromSpec) ≫ f = Spec.map β ≫ hV.fromSpec ≫ f := Category.assoc _ _ _
    _ = Spec.map β ≫ Spec.map (f.appLE U V hVU) ≫ hU.fromSpec := by
          rw [← hU.SpecMap_appLE_fromSpec f hV hVU]
    _ = Spec.map (f.appLE U V hVU ≫ β) ≫ hU.fromSpec := by
          rw [← Category.assoc, ← Spec.map_comp]
    _ = Spec.map Φ ≫ Spec.map φ ≫ hU.fromSpec := by rw [← h, Spec.map_comp, Category.assoc]

/-- Pure transcendence of the residue field extension of a ring map `φ : Γ(S, U) ⟶ A` at primes
`𝔭 = φ⁻¹ Q` passes to the residue field extension of `Spec A → S` at `Q`. -/
theorem purelyTranscendental_residueField_specMap_comp_fromSpec {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) {A : CommRingCat.{u}} (φ : Γ(S, U) ⟶ A) (pp : PrimeSpectrum Γ(S, U))
    (Q : PrimeSpectrum A) (hQp : pp.asIdeal = Q.asIdeal.comap φ.hom) {y₀ : Spec A}
    (hQy : (Q : Spec A) = y₀) {s : S} (hy : (Spec.map φ ≫ hU.fromSpec) y₀ = s)
    (hpt : letI := (Ideal.ResidueField.map pp.asIdeal Q.asIdeal φ.hom hQp).toAlgebra
      PurelyTranscendental pp.asIdeal.ResidueField Q.asIdeal.ResidueField) :
    letI := (((S.residueFieldCongr hy).inv ≫
      (Spec.map φ ≫ hU.fromSpec).residueFieldMap y₀).hom).toAlgebra
    PurelyTranscendental (S.residueField s) ((Spec A).residueField y₀) := by
  have hpt' : (Spec.map φ).base Q = pp := PrimeSpectrum.ext hQp.symm
  have hppy : pp = (Spec.map φ).base y₀ :=
    hpt'.symm.trans (congrArg (fun z => (Spec.map φ).base z) hQy)
  have hU2 : hU.fromSpec ((Spec.map φ).base y₀) = s := hy
  have hUpp : hU.fromSpec pp = s := by rwa [hppy]
  have hUopen : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  set Λ : S.residueField s ⟶ (Spec Γ(S, U)).residueField pp :=
    (S.residueFieldCongr hUpp).inv ≫ hU.fromSpec.residueFieldMap pp with hΛ
  have : IsIso (hU.fromSpec.residueFieldMap pp) :=
    (fun _ => inferInstance : ∀ p' : ↥(Spec Γ(S, U)), IsIso (hU.fromSpec.residueFieldMap p')) pp
  have hΛiso : IsIso Λ := by
    rw [hΛ]
    infer_instance
  set eR : pp.asIdeal.ResidueField ≃+* ↥(S.residueField s) :=
    ((Scheme.Spec.residueFieldIso Γ(S, U) pp).symm ≪≫
      (asIso Λ).symm).commRingCatIsoToRingEquiv
  set eM : Q.asIdeal.ResidueField ≃+* ↥((Spec A).residueField y₀) :=
    ((Scheme.Spec.residueFieldIso A Q).symm ≪≫
      (Spec A).residueFieldCongr hQy).commRingCatIsoToRingEquiv
  let instAlg1 : Algebra pp.asIdeal.ResidueField Q.asIdeal.ResidueField :=
    (Ideal.ResidueField.map pp.asIdeal Q.asIdeal _ hQp).toAlgebra
  let instAlg2 : Algebra ↥(S.residueField s) ↥((Spec A).residueField y₀) :=
    (((S.residueFieldCongr hy).inv ≫ (Spec.map φ ≫ hU.fromSpec).residueFieldMap y₀).hom).toAlgebra
  have hcompat : ∀ z : pp.asIdeal.ResidueField,
      eM (@algebraMap _ _ _ _ instAlg1 z) = @algebraMap _ _ _ _ instAlg2 (eR z) := by
    intro z
    obtain ⟨w, rfl⟩ := eR.symm.surjective z
    rw [RingEquiv.apply_symm_apply]
    have hbridge := residueFieldMap_specMap_apply_of_eq φ pp Q hQp hpt' (Λ w)
    have hcompmap := Scheme.residueFieldMap_comp (f := Spec.map φ) hU.fromSpec y₀
    have hfinal : @algebraMap _ _ _ _ instAlg2 w =
        (Spec.map φ).residueFieldMap y₀
          (hU.fromSpec.residueFieldMap ((Spec.map φ) y₀) ((S.residueFieldCongr hy).inv w)) :=
      congrArg (fun m : S.residueField ((Spec.map φ ≫ hU.fromSpec) y₀) ⟶
          (Spec A).residueField y₀ => m ((S.residueFieldCongr hy).inv w)) hcompmap
    rw [hfinal]
    calc eM (@algebraMap _ _ _ _ instAlg1 (eR.symm w))
        = ((Spec A).residueFieldCongr hQy).hom
            ((Spec.map φ).residueFieldMap Q
              (((Spec Γ(S, U)).residueFieldCongr hpt').inv (Λ w))) :=
          congrArg _ ((congrArg (fun u => (Scheme.Spec.residueFieldIso A Q).inv u)
            hbridge).symm.trans ((Scheme.Spec.residueFieldIso A Q).hom_inv_id_apply _))
      _ = (Spec.map φ).residueFieldMap y₀
            (((Spec Γ(S, U)).residueFieldCongr hppy.symm).inv (Λ w)) :=
          residueFieldCongr_hom_residueFieldMap (Spec.map φ) hQy hpt' hppy.symm (Λ w)
      _ = (Spec.map φ).residueFieldMap y₀
            (hU.fromSpec.residueFieldMap ((Spec.map φ) y₀) ((S.residueFieldCongr hy).inv w)) := by
          refine congrArg _ ?_
          exact residueFieldCongr_hom_residueFieldMap hU.fromSpec hppy hUpp hU2 w
  exact CodexAIGC.Stacks.Flatness.purelyTranscendental_of_ringEquiv
    eR.symm eM (fun z => by simpa using (hcompat (eR.symm z)).symm) hpt

/-- **The factorisation of Stacks 052E over affine opens.** The conclusion of
`exists_quasiFinite_over_affineSpace`, for affine opens `U ⊆ S` and `V ⊆ f⁻¹ U` with `x ∈ V`. -/
theorem exists_quasiFinite_over_affineSpace_of_isAffineOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) (n : ℕ)
    (hdim : AffineModules.topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = n) {U : S.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (hxU : f x ∈ U) (hxV : x ∈ V) :
    ∃ (X₀ Y₀ : Scheme.{u}) (ι : X₀ ⟶ X) (π₀ : X₀ ⟶ Y₀) (hY : Y₀ ⟶ S) (x₀ : X₀),
      IsOpenImmersion ι ∧ ι x₀ = x ∧ SmoothOfRelativeDimension n hY ∧
      LocallyOfFiniteType π₀ ∧ IsIsolatedPoint (π₀.asFiber x₀) ∧
      ι ≫ f = π₀ ≫ hY ∧
      ∃ hy : hY (π₀ x₀) = f x,
        letI : Algebra (S.residueField (f x)) (Y₀.residueField (π₀ x₀)) :=
          (((S.residueFieldCongr hy).inv ≫ hY.residueFieldMap (π₀ x₀)).hom).toAlgebra
        PurelyTranscendental (S.residueField (f x)) (Y₀.residueField (π₀ x₀)) := by
  classical
  have hfiniteType : (f.appLE U V hVU).hom.FiniteType := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have hlies : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.LiesOver
      (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal :=
    ⟨congr(($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV (f := f))).1).symm⟩
  have hdim' := relativeDimensionAt_appLE_eq_of_fiber_dim f hU hV hVU hxV hdim
  obtain ⟨a, ha, b, hb, Φ, Q, hcomm, hft, hqf, hQdef, hQp, hpt⟩ :=
    CodexAIGC.Stacks.QuasiFiniteAffineSpaceResidue431.exists_quasiFinite_mvPolynomial_away_purelyTranscendental
      (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal (hV.primeIdealOf ⟨x, hxV⟩).asIdeal hdim'
  obtain ⟨hQBprime, hQBq⟩ := isPrime_map_away_and_comap_eq (hV.primeIdealOf ⟨x, hxV⟩).asIdeal hb
  set β : Γ(X, V) ⟶ CommRingCat.of (Localization.Away b) :=
    CommRingCat.ofHom (algebraMap ↥Γ(X, V) (Localization.Away b))
  set α : Γ(S, U) ⟶ CommRingCat.of (Localization.Away a) :=
    CommRingCat.ofHom (algebraMap ↥Γ(S, U) (Localization.Away a))
  set γ : CommRingCat.of (Localization.Away a) ⟶
      CommRingCat.of (MvPolynomial (Fin n) (Localization.Away a)) := CommRingCat.ofHom C
  set Φ' : CommRingCat.of (MvPolynomial (Fin n) (Localization.Away a)) ⟶
      CommRingCat.of (Localization.Away b) := CommRingCat.ofHom Φ
  set ι : Spec (CommRingCat.of (Localization.Away b)) ⟶ X := Spec.map β ≫ hV.fromSpec with hι
  set hYm : Spec (CommRingCat.of (MvPolynomial (Fin n) (Localization.Away a))) ⟶ S :=
    Spec.map (α ≫ γ) ≫ hU.fromSpec
  set x₀ : PrimeSpectrum (Localization.Away b) :=
    ⟨(hV.primeIdealOf ⟨x, hxV⟩).asIdeal.map (algebraMap ↥Γ(X, V) (Localization.Away b)), hQBprime⟩
  have hιx : ι x₀ = x := by
    have h1 : (Spec.map β).base x₀ = hV.primeIdealOf ⟨x, hxV⟩ := PrimeSpectrum.ext hQBq
    change hV.fromSpec ((Spec.map β).base x₀) = x
    rw [h1]
    exact hV.fromSpec_primeIdealOf _
  have hιopen : IsOpenImmersion ι := by
    have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
    rw [hι]
    infer_instance
  have hsq : ι ≫ f = Spec.map Φ' ≫ hYm := by
    refine specMap_fromSpec_comp_eq_of_comp_eq f hU hV hVU (α ≫ γ) Φ' β (CommRingCat.hom_ext ?_)
    change Φ.comp ((MvPolynomial.C).comp (algebraMap ↥Γ(S, U) (Localization.Away a))) =
      (algebraMap ↥Γ(X, V) (Localization.Away b)).comp (f.appLE U V hVU).hom
    rw [hcomm, ← (f.appLE U V hVU).hom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_eq]
  have hπft : LocallyOfFiniteType (Spec.map Φ') :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hft
  have : LocallyQuasiFinite (Spec.map Φ') :=
    (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr hqf
  have hy : hYm ((Spec.map Φ') x₀) = f x :=
    (congrArg (fun g : Spec (CommRingCat.of (Localization.Away b)) ⟶ S => g x₀) hsq).symm.trans
      (congrArg (fun z : ↥X => f z) hιx)
  exact ⟨_, _, ι, Spec.map Φ', hYm, x₀, hιopen, hιx,
    smoothOfRelativeDimension_specMap_away_C_comp_fromSpec hU a n, hπft,
    (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber).mp ((Spec.map Φ').quasiFiniteAt x₀),
    hsq, hy, purelyTranscendental_residueField_specMap_comp_fromSpec hU (α ≫ γ) _ Q hQp
      (y₀ := (Spec.map Φ') x₀) (PrimeSpectrum.ext hQdef) hy hpt⟩

/-- **The factorisation of Stacks 052E through affine space.** A morphism `f : X ⟶ S` locally of
finite type whose fibre through `x` has local dimension `n` factors, on an open neighbourhood
`X₀` of `x`, as a morphism `π₀` which is locally of finite type and has `x` isolated in its
fibre, followed by a morphism `Y₀ ⟶ S` smooth of relative dimension `n`; and the residue field
of `Y₀` at `π₀ x` is a purely transcendental extension of the residue field of `S` at `f x`. -/
theorem exists_quasiFinite_over_affineSpace
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) (n : ℕ)
    (hdim : AffineModules.topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = n) :
    ∃ (X₀ Y₀ : Scheme.{u}) (ι : X₀ ⟶ X) (π₀ : X₀ ⟶ Y₀) (hY : Y₀ ⟶ S) (x₀ : X₀),
      IsOpenImmersion ι ∧ ι x₀ = x ∧ SmoothOfRelativeDimension n hY ∧
      LocallyOfFiniteType π₀ ∧ IsIsolatedPoint (π₀.asFiber x₀) ∧
      ι ≫ f = π₀ ≫ hY ∧
      ∃ hy : hY (π₀ x₀) = f x,
        letI : Algebra (S.residueField (f x)) (Y₀.residueField (π₀ x₀)) :=
          (((S.residueFieldCongr hy).inv ≫ hY.residueFieldMap (π₀ x₀)).hom).toAlgebra
        PurelyTranscendental (S.residueField (f x)) (Y₀.residueField (π₀ x₀)) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU : V ≤ f ⁻¹ᵁ U⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).2
  exact exists_quasiFinite_over_affineSpace_of_isAffineOpen f x n hdim hU hV hVU hxU hxV


end CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431

#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.IsIsolatedPoint
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.isIsolatedPoint_iff
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.residueFieldMap_specMap
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.residueFieldMap_specMap_apply
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.residueFieldMap_specMap_apply_of_eq
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.smoothOfRelativeDimension_comp_zero
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.residueFieldCongr_hom_residueFieldMap
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.smoothOfRelativeDimension_specMap_away_C_comp_fromSpec
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.specMap_fromSpec_comp_eq_of_comp_eq
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.purelyTranscendental_residueField_specMap_comp_fromSpec
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.exists_quasiFinite_over_affineSpace_of_isAffineOpen
#print axioms CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431.exists_quasiFinite_over_affineSpace
