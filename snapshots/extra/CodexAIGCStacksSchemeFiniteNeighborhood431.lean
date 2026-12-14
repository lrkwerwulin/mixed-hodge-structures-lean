import CodexAIGCStacksFiniteOverSmoothAffineFactorization431
import CodexAIGCStacksEtaleFiniteNeighborhood431
import CodexAIGCStacksElementaryEtaleBaseChange431
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.Etale.QuasiFinite

/-!
SPDX-License-Identifier: Apache-2.0

Source-only draft of the complete global finite-neighbourhood existence step
of fixed-c496 Flatness/FiniteNeighborhood.lean, Stacks 02LK.  The original
locally finite type morphism, point and isolated-fibre input are retained.
The output is an elementary etale neighbourhood, an actual open subscheme
of the original categorical pullback, finiteness, exactly one point over the
distinguished base point, and its original image and residue-field iso.

The native431 00UJ witnesses are used on genuine affine neighbourhoods.
The resulting tensor scheme maps openly into the original scheme pullback;
its principal finite block gives the open image.  No affine-only conclusion,
Henselian or Noetherian hypothesis, expected finite neighbourhood, geometric
fibre uniqueness, target residue iso or comparison iso is taken as input.

The affine residue comparison and the elementary-etale base-change residue
iso are existing proved public interfaces; no foreign private alias is used.
The isolated-point definition is the one already selected in the affine
factorization source, not a second definition.  The full source and all
parents still require a source freeze and an independent review.  No Lean,
scanner, Cache, native compile or current-environment reuse is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace CodexAIGC.Stacks.SchemeFiniteNeighborhood431

/-- Read an actual equality of scheme composites at the same point. -/
private theorem apply_eq_of_comp_eq {X Y Z : Scheme.{u}}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z} (h : a ≫ b = c) (x : X) :
    b (a x) = c x := by
  simpa only [Scheme.Hom.comp_apply] using congrArg (fun k : X ⟶ Z => k x) h

/-- Compose the actual residue-field isomorphisms, in contravariant order. -/
private theorem isIso_residueFieldMap_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (hf : IsIso (f.residueFieldMap x)) (hg : IsIso (g.residueFieldMap (f x))) :
    IsIso ((f ≫ g).residueFieldMap x) := by
  letI := hf
  letI := hg
  rw [Scheme.residueFieldMap_comp]
  infer_instance

/-- The actual first projection of an elementary etale base change preserves
residue fields over the original distinguished point. -/
private theorem pullback_fst_residueFieldMap_isIso_of_elementary
    {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    (U : EtaleNeighborhood S s) (hU : U.IsElementary)
    (y : (pullback f U.toBase : Scheme).carrier)
    (hy : pullback.snd f U.toBase y = U.point) :
    IsIso ((pullback.fst f U.toBase).residueFieldMap y) :=
  ElementaryEtaleBaseChange431.isIso_residueFieldMap_fst_of_isPullback
    (IsPullback.of_hasPullback f U.toBase) U.point (U.isElementary_iff.mp hU) y hy

/-- The original finite-open, unique-point and residue-field conditions. -/
def IsFiniteNeighborhoodAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    (U : EtaleNeighborhood S (f x))
    (V : (pullback f U.toBase).Opens) : Prop :=
  IsFinite (V.ι ≫ pullback.snd f U.toBase) ∧
    (∃! v : V, (V.ι ≫ pullback.snd f U.toBase) v = U.point) ∧
    ∀ v : V, (V.ι ≫ pullback.snd f U.toBase) v = U.point →
      (V.ι ≫ pullback.fst f U.toBase) v = x ∧
        IsIso ((V.ι ≫ pullback.fst f U.toBase).residueFieldMap v)

/-- A finite open after an elementary étale change of the base, with its distinguished-fibre
and residue-field specifications. -/
structure FiniteNeighborhoodAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) where
  /-- The elementary étale neighbourhood of the image point to which we pass. -/
  neighborhood : EtaleNeighborhood S (f x)
  /-- The neighbourhood is elementary. -/
  elementary : neighborhood.IsElementary
  /-- The open subscheme of the base change which is finite over the new base. -/
  openSubscheme : (pullback f neighborhood.toBase).Opens
  /-- The finiteness, uniqueness and residue-field properties of the open subscheme. -/
  spec : IsFiniteNeighborhoodAt f x neighborhood openSubscheme

/-- A locally finite type morphism becomes finite near a point isolated in its fibre after an
elementary étale base change. -/
theorem exists_etaleNeighborhood_finiteAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) (hx : FiniteOverSmoothAffineFactorization431.IsIsolatedPoint (f.asFiber x)) :
    Nonempty (FiniteNeighborhoodAt f x) := by
  classical
  have hxopen : IsOpen ({f.asFiber x} : Set (f.fiber (f x))) := hx
  have hq : f.QuasiFiniteAt x := (f.quasiFiniteAt_iff_isOpen_singleton_asFiber).mpr hxopen
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hUV : V ≤ f ⁻¹ᵁ U⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).2
  have hfiniteType : (f.appLE U V hUV).hom.FiniteType := f.finiteType_appLE hU hV hUV
  algebraize [(f.appLE U V hUV).hom]
  have hpq : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.LiesOver
      (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal := by
    have hEq := (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hUV hxV).symm
    exact ⟨congr(($hEq).1)⟩
  have hquasi : Algebra.QuasiFiniteAt Γ(S, U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hq.quasiFiniteAt hV hU hUV hxV
  obtain ⟨R, _, _, _, P, hP, hPp, e, he, P', hP', hP'P, hP'q, heP', hbij, hfinite, hunique⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq
      (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have hAwayFinite : (algebraMap R (Localization.Away e)).Finite :=
    RingHom.finite_algebraMap.mpr hfinite
  let φ : Γ(S, U) ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap Γ(S, U) R)
  have hφ : φ.hom.Etale := RingHom.etale_algebraMap.mpr inferInstance
  have : Etale (Spec.map φ) := HasRingHomProperty.Spec_iff.mpr hφ
  let e₁ : Spec (CommRingCat.of (R ⊗[Γ(S, U)] Γ(X, V))) ≅
      pullback (Spec.map (f.appLE U V hUV)) (Spec.map φ) :=
    (pullbackSpecIso _ _ _).symm ≪≫ pullbackSymmetry _ _
  have he₁ : e₁.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
    dsimp [e₁, RingHom.algebraMap_toAlgebra]
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullbackSpecIso_inv_snd ..
  let g : Spec (CommRingCat.of (R ⊗[Γ(S, U)] Γ(X, V))) ⟶
      pullback f (Spec.map φ ≫ hU.fromSpec) :=
    e₁.hom ≫ pullback.map _ _ _ _ hV.fromSpec (𝟙 _) hU.fromSpec
      (IsAffineOpen.SpecMap_appLE_fromSpec ..) (by simp)
  have : IsOpenImmersion hV.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hV
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have : Mono hU.fromSpec := inferInstance
  have : Etale (Spec.map φ ≫ hU.fromSpec) := by infer_instance
  have : IsOpenImmersion g := by
    dsimp [g]
    infer_instance
  let W₁ := g ''ᵁ PrimeSpectrum.basicOpen e
  have hsndSpec : e₁.hom ≫ pullback.snd (Spec.map (f.appLE U V hUV)) (Spec.map φ) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    change ((pullbackSpecIso _ R _).inv ≫
      (pullbackSymmetry (Spec.map φ) (Spec.map (f.appLE U V hUV))).hom) ≫
      pullback.snd (Spec.map (f.appLE U V hUV)) (Spec.map φ) = _
    calc
      _ = (pullbackSpecIso _ R _).inv ≫
          pullback.fst (Spec.map φ) (Spec.map (f.appLE U V hUV)) := by
        simp only [Category.assoc, pullbackSymmetry_hom_comp_snd]
      _ = _ := pullbackSpecIso_inv_fst Γ(S, U) R Γ(X, V)
  have hgsnd : g ≫ pullback.snd f (Spec.map φ ≫ hU.fromSpec) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    dsimp only [g]
    simp only [Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id]
    exact hsndSpec
  have hWfinite : IsFinite (W₁.ι ≫ pullback.snd f (Spec.map φ ≫ hU.fromSpec)) := by
    let ι : Spec (CommRingCat.of (Localization.Away e)) ⟶
        pullback f (Spec.map φ ≫ hU.fromSpec) :=
      Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ g
    have hι : ι.opensRange = W₁ := by
      simp only [Scheme.Hom.opensRange_comp, ι, W₁]
      congr 1
      exact TopologicalSpace.Opens.ext <| PrimeSpectrum.localization_away_comap_range _ _
    have hResp : MorphismProperty.RespectsIso @IsFinite :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [← hι, ← MorphismProperty.cancel_left_of_respectsIso @IsFinite
      (Scheme.Hom.isoOpensRange _).hom]
    have hcomp : (Scheme.Hom.isoOpensRange ι).hom ≫ ι.opensRange.ι ≫
        pullback.snd f (Spec.map φ ≫ hU.fromSpec) =
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away e))) := by
      rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
      calc
        ι ≫ pullback.snd f (Spec.map φ ≫ hU.fromSpec) =
            Spec.map (CommRingCat.ofHom (algebraMap (R ⊗[Γ(S, U)] Γ(X, V))
              (Localization.Away e))) ≫ g ≫
              pullback.snd f (Spec.map φ ≫ hU.fromSpec) := Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom (algebraMap (R ⊗[Γ(S, U)] Γ(X, V))
              (Localization.Away e))) ≫
              Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
          rw [hgsnd]
        _ = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away e))) := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [hcomp]
    exact (IsFinite.SpecMap_iff _).2 hAwayFinite
  let U' : EtaleNeighborhood S (f x) :=
    { scheme := Spec (CommRingCat.of R)
      point := ⟨P, hP⟩
      toBase := Spec.map φ ≫ hU.fromSpec
      map_point := by
        have hp : (Spec.map φ) (⟨P, hP⟩ : PrimeSpectrum R) =
            hU.primeIdealOf ⟨f x, hxU⟩ := by
          apply PrimeSpectrum.ext
          change Ideal.under Γ(S, U) P = (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal
          exact (Ideal.over_def P _).symm
        change hU.fromSpec ((Spec.map φ) (⟨P, hP⟩ : PrimeSpectrum R)) = f x
        rw [hp]
        exact hU.fromSpec_primeIdealOf ⟨f x, hxU⟩ }
  have hpResidue : P.comap (algebraMap Γ(S, U) R) = (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal := by
    simpa only [Ideal.under] using (Ideal.over_def P _).symm
  have hspecres : IsIso ((Spec.map φ).residueFieldMap U'.point) :=
    EtaleFiniteNeighborhood431.isIso_residueFieldMap_of_bijective φ U'.point
      (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal hpResidue.symm hbij
  have hfromres : IsIso (hU.fromSpec.residueFieldMap ((Spec.map φ) U'.point)) := inferInstance
  have hU'elem : U'.IsElementary :=
    U'.isElementary_iff.mpr
      (isIso_residueFieldMap_comp (Spec.map φ) hU.fromSpec U'.point hspecres hfromres)
  refine ⟨⟨U', hU'elem, W₁, ?_⟩⟩
  let ψ : CommRingCat.of R ⟶ CommRingCat.of (R ⊗[Γ(S, U)] Γ(X, V)) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  have hgbase : g ≫ pullback.snd f U'.toBase = Spec.map ψ := hgsnd
  let q₀ : PrimeSpectrum (R ⊗[Γ(S, U)] Γ(X, V)) := ⟨P', hP'⟩
  have hq₀open : q₀ ∈ PrimeSpectrum.basicOpen e := heP'
  have hq₀base : Spec.map ψ q₀ = U'.point := by
    apply PrimeSpectrum.ext
    change P'.comap Algebra.TensorProduct.includeLeftRingHom = P
    exact (P'.over_def P).symm
  let v₀ : W₁ := ⟨g q₀, by
    change g q₀ ∈ g ''ᵁ PrimeSpectrum.basicOpen e
    exact ⟨q₀, hq₀open, rfl⟩⟩
  have hv₀base : (W₁.ι ≫ pullback.snd f U'.toBase) v₀ = U'.point :=
    (Scheme.Hom.comp_apply W₁.ι (pullback.snd f U'.toBase) v₀).trans
      ((apply_eq_of_comp_eq hgbase q₀).trans hq₀base)
  have hv₀x : (W₁.ι ≫ pullback.fst f U'.toBase) v₀ = x := by
    let ιR : CommRingCat.of Γ(X, V) ⟶ CommRingCat.of (R ⊗[Γ(S, U)] Γ(X, V)) :=
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        Γ(X, V) →+* (R ⊗[Γ(S, U)] Γ(X, V)))
    have hprime : (⟨P'.comap ιR.hom, inferInstance⟩ : PrimeSpectrum Γ(X, V)) =
        hV.primeIdealOf ⟨x, hxV⟩ := PrimeSpectrum.ext hP'q
    have hgfst : g ≫ pullback.fst f U'.toBase = Spec.map ιR ≫ hV.fromSpec := by
      dsimp only [g, U']
      simp only [Category.assoc, pullback.map, pullback.lift_fst]
      rw [← Category.assoc, he₁]
    calc
      (W₁.ι ≫ pullback.fst f U'.toBase) v₀ = hV.fromSpec (Spec.map ιR q₀) :=
        (Scheme.Hom.comp_apply W₁.ι (pullback.fst f U'.toBase) v₀).trans
          ((apply_eq_of_comp_eq hgfst q₀).trans
            (Scheme.Hom.comp_apply (Spec.map ιR) hV.fromSpec q₀))
      _ = hV.fromSpec (hV.primeIdealOf ⟨x, hxV⟩) := congrArg hV.fromSpec hprime
      _ = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  have hιres : IsIso (W₁.ι.residueFieldMap v₀) := by infer_instance
  have hv₀res : IsIso ((W₁.ι ≫ pullback.fst f U'.toBase).residueFieldMap v₀) :=
    isIso_residueFieldMap_comp W₁.ι (pullback.fst f U'.toBase) v₀ hιres
      (pullback_fst_residueFieldMap_isIso_of_elementary f (f x) U' hU'elem v₀.1 hv₀base)
  have huniq (z : W₁) (hz : (W₁.ι ≫ pullback.snd f U'.toBase) z = U'.point) : z = v₀ := by
    have hmem := z.2
    change z.1 ∈ g ''ᵁ PrimeSpectrum.basicOpen e at hmem
    obtain ⟨q, hqe, hqz⟩ := hmem
    have hqbase : Spec.map ψ q = U'.point := by
      calc
        Spec.map ψ q = pullback.snd f U'.toBase (g q) := (apply_eq_of_comp_eq hgbase q).symm
        _ = pullback.snd f U'.toBase (W₁.ι z) := congrArg _ hqz
        _ = U'.point :=
          (Scheme.Hom.comp_apply W₁.ι (pullback.snd f U'.toBase) z).symm.trans hz
    have hqlies : q.asIdeal.LiesOver P := by
      refine ⟨?_⟩
      have heq := congrArg (fun y : PrimeSpectrum R => y.asIdeal) hqbase
      change P = q.asIdeal.comap Algebra.TensorProduct.includeLeftRingHom
      exact heq.symm
    have hnot : e ∉ q.asIdeal := hqe
    have hqP : q.asIdeal = P' := hunique q.asIdeal q.isPrime hqlies hnot
    exact Subtype.ext (hqz.symm.trans (congrArg g (PrimeSpectrum.ext hqP)))
  refine ⟨hWfinite, ⟨v₀, hv₀base, huniq⟩, ?_⟩
  intro z hz
  rw [huniq z hz]
  exact ⟨hv₀x, hv₀res⟩

/-- A choice of finite neighbourhood of a point isolated in its fibre. -/
noncomputable def finiteNeighborhoodAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) (hx : FiniteOverSmoothAffineFactorization431.IsIsolatedPoint (f.asFiber x)) :
    FiniteNeighborhoodAt f x :=
  Classical.choice (exists_etaleNeighborhood_finiteAt f x hx)

end CodexAIGC.Stacks.SchemeFiniteNeighborhood431

#print axioms CodexAIGC.Stacks.SchemeFiniteNeighborhood431.IsFiniteNeighborhoodAt
#print axioms CodexAIGC.Stacks.SchemeFiniteNeighborhood431.FiniteNeighborhoodAt
#print axioms CodexAIGC.Stacks.SchemeFiniteNeighborhood431.exists_etaleNeighborhood_finiteAt
#print axioms CodexAIGC.Stacks.SchemeFiniteNeighborhood431.finiteNeighborhoodAt
