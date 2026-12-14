import CodexAIGCStacksFiniteOverSmoothResidueTransport431
import CodexAIGCStacksEtaleNeighborhood431
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.Ring.Constructions

/-!
SPDX-License-Identifier: Apache-2.0

The actual affine-scheme output of native431 Stacks 00UJ.  The base ring is
arbitrary.  The rings, tensor product, localization, distinguished points and
maps below are the literal objects supplied by the native theorem.  In
particular, no Henselian, Noetherian, finite-neighborhood or comparison-isomorphism
hypothesis is added.  This source does not prove all of 057K/057L.

Source-only: Lean/scanner/kernel acceptance remains pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace CodexAIGC.Stacks.EtaleFiniteNeighborhood431

/-- Identify the actual scheme residue map with the actual ideal residue map,
using the independently ported affine residue comparison square. -/
theorem residueFieldMap_conjugate {R A : CommRingCat.{u}} (f : R ⟶ A) (z : Spec A) :
    (Scheme.Spec.residueFieldIso R ((Spec.map f) z)).inv ≫
        (Spec.map f).residueFieldMap z ≫ (Scheme.Spec.residueFieldIso A z).hom =
      CommRingCat.ofHom (Ideal.ResidueField.map ((Spec.map f) z).asIdeal
        z.asIdeal f.hom rfl) := by
  apply CommRingCat.hom_ext
  apply Ideal.ResidueField.ringHom_ext
  ext r
  have h := congrArg (fun k => k ≫ (Scheme.Spec.residueFieldIso A z).hom)
    (CodexAIGC.Stacks.Flatness.residueFieldIso_square f z)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  have hr := congrArg (fun k => k.hom r) h
  simpa only [CommRingCat.comp_apply, CommRingCat.hom_ofHom,
    RingHom.comp_apply, Ideal.ResidueField.map_algebraMap] using hr

/-- A bijective ideal residue-field map makes the literal Spec residue map an
isomorphism; the old prime and its identifying equality remain explicit. -/
theorem isIso_residueFieldMap_of_bijective {R A : CommRingCat.{u}}
    (f : R ⟶ A) (z : Spec A) (I : Ideal R) [I.IsPrime]
    (hI : I = z.asIdeal.comap f.hom)
    (hκ : Function.Bijective (Ideal.ResidueField.map I z.asIdeal f.hom hI)) :
    IsIso ((Spec.map f).residueFieldMap z) := by
  subst I
  have hmap : IsIso (CommRingCat.ofHom (Ideal.ResidueField.map
      ((Spec.map f) z).asIdeal z.asIdeal f.hom rfl)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hκ
  have h : IsIso ((Scheme.Spec.residueFieldIso R ((Spec.map f) z)).inv ≫
      (Spec.map f).residueFieldMap z ≫ (Scheme.Spec.residueFieldIso A z).hom) := by
    rw [residueFieldMap_conjugate]
    exact hmap
  simpa only [isIso_comp_left_iff, isIso_comp_right_iff] using h

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The genuine ring/prime witnesses of native 00UJ, with their original maps.
The finite block is `Localization.Away e` in the original tensor product. -/
structure Data (p : PrimeSpectrum R) (q : PrimeSpectrum S) where
  baseRing : Type u
  [baseCommRing : CommRing baseRing]
  [baseAlgebra : Algebra R baseRing]
  [baseEtale : Algebra.Etale R baseRing]
  basePoint : PrimeSpectrum baseRing
  [baseLiesOver : basePoint.asIdeal.LiesOver p.asIdeal]
  e : baseRing ⊗[R] S
  idempotent : IsIdempotentElem e
  tensorPoint : PrimeSpectrum (baseRing ⊗[R] S)
  [tensorLiesOver : tensorPoint.asIdeal.LiesOver basePoint.asIdeal]
  source_prime_eq : tensorPoint.asIdeal.comap
    Algebra.TensorProduct.includeRight.toRingHom = q.asIdeal
  avoids : e ∉ tensorPoint.asIdeal
  residue_bijective : Function.Bijective (Ideal.ResidueField.mapₐ p.asIdeal
    basePoint.asIdeal (Algebra.ofId R baseRing) (basePoint.asIdeal.over_def p.asIdeal))
  [pieceFinite : Module.Finite baseRing (Localization.Away e)]
  unique_tensor_prime : ∀ Q : Ideal (baseRing ⊗[R] S), Q.IsPrime →
    Q.LiesOver basePoint.asIdeal → e ∉ Q → Q = tensorPoint.asIdeal

attribute [instance] Data.baseCommRing Data.baseAlgebra Data.baseEtale
  Data.baseLiesOver Data.tensorLiesOver Data.pieceFinite

/-- Native 00UJ supplies all witnesses over an arbitrary base ring. -/
theorem nonempty_data [Algebra.FiniteType R S] (p : PrimeSpectrum R) (q : PrimeSpectrum S)
    [q.asIdeal.LiesOver p.asIdeal] [Algebra.QuasiFiniteAt R q.asIdeal] :
    Nonempty (Data R S p q) := by
  obtain ⟨R', hR', hA, hE, P, hP, hPp, e, he, Q, hQ, hQP,
    hQq, heQ, hκ, hfin, huniq⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq p.asIdeal q.asIdeal
  letI := hR'
  letI := hA
  letI := hE
  exact ⟨{
    baseRing := R'
    baseCommRing := hR'
    baseAlgebra := hA
    baseEtale := hE
    basePoint := ⟨P, hP⟩
    baseLiesOver := hPp
    e := e
    idempotent := he
    tensorPoint := ⟨Q, hQ⟩
    tensorLiesOver := hQP
    source_prime_eq := hQq
    avoids := heQ
    residue_bijective := hκ
    pieceFinite := hfin
    unique_tensor_prime := huniq }⟩

namespace Data

variable {R S} {p : PrimeSpectrum R} {q : PrimeSpectrum S} (d : Data R S p q)

abbrev baseScheme : Scheme.{u} := Spec (.of d.baseRing)
abbrev tensorScheme : Scheme.{u} := Spec (.of (d.baseRing ⊗[R] S))
abbrev pieceScheme : Scheme.{u} := Spec (.of (Localization.Away d.e))

def baseMap : d.baseScheme ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R d.baseRing))

def tensorToBase : d.tensorScheme ⟶ d.baseScheme :=
  Spec.map (CommRingCat.ofHom (algebraMap d.baseRing (d.baseRing ⊗[R] S)))

def tensorToSource : d.tensorScheme ⟶ Spec (.of S) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)

def pieceToTensor : d.pieceScheme ⟶ d.tensorScheme :=
  Spec.map (CommRingCat.ofHom (algebraMap (d.baseRing ⊗[R] S) (Localization.Away d.e)))

def pieceToBase : d.pieceScheme ⟶ d.baseScheme :=
  Spec.map (CommRingCat.ofHom (algebraMap d.baseRing (Localization.Away d.e)))

def pieceToSource : d.pieceScheme ⟶ Spec (.of S) :=
  d.pieceToTensor ≫ d.tensorToSource

theorem baseMap_etale : Etale d.baseMap := by
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

local instance : Etale d.baseMap := d.baseMap_etale

/-- The actual tensor square, with its canonical includeLeft/includeRight maps. -/
theorem tensor_square : IsPullback d.tensorToBase d.tensorToSource d.baseMap
    (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R d.baseRing S)

theorem tensorToSource_etale : Etale d.tensorToSource := by
  exact MorphismProperty.of_isPullback (P := @Etale) d.tensor_square inferInstance

local instance : Etale d.tensorToSource := d.tensorToSource_etale

theorem pieceToTensor_isOpenImmersion : IsOpenImmersion d.pieceToTensor := by
  dsimp [pieceToTensor]
  infer_instance

local instance : IsOpenImmersion d.pieceToTensor := d.pieceToTensor_isOpenImmersion

theorem pieceToTensor_range : Set.range d.pieceToTensor =
    (PrimeSpectrum.basicOpen d.e : Set d.tensorScheme) := by
  exact PrimeSpectrum.localization_away_comap_range (Localization.Away d.e) d.e

/-- The finite block is an actual clopen subscheme of the tensor product. -/
theorem pieceToTensor_isClopen_range : IsClopen (Set.range d.pieceToTensor) := by
  rw [pieceToTensor_range]
  exact PrimeSpectrum.isClopen_basicOpen_of_mul_add d.e (1 - d.e)
    (by simp [mul_sub, d.idempotent.eq]) (by simp)

theorem pieceToBase_isFinite : IsFinite d.pieceToBase := by
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

theorem pieceToSource_etale : Etale d.pieceToSource := by
  dsimp [pieceToSource]
  infer_instance

/-- The structural map to the new base agrees with the actual localization
inclusion followed by tensor projection. -/
theorem piece_base_triangle : d.pieceToTensor ≫ d.tensorToBase = d.pieceToBase := by
  simp only [pieceToTensor, tensorToBase, pieceToBase, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- The finite block and the original source have the same map to Spec R. -/
theorem over_original_base : d.pieceToBase ≫ d.baseMap =
    d.pieceToSource ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  rw [← piece_base_triangle]
  simpa only [pieceToSource, Category.assoc] using
    congrArg (fun k => d.pieceToTensor ≫ k) d.tensor_square.w

theorem basePoint_map : d.baseMap d.basePoint = p := by
  apply PrimeSpectrum.ext
  exact (d.basePoint.asIdeal.over_def p.asIdeal).symm

theorem tensorPoint_base : d.tensorToBase d.tensorPoint = d.basePoint := by
  apply PrimeSpectrum.ext
  exact (d.tensorPoint.asIdeal.over_def d.basePoint.asIdeal).symm

theorem tensorPoint_source : d.tensorToSource d.tensorPoint = q := by
  exact PrimeSpectrum.ext d.source_prime_eq

/-- A genuine point of the actual finite localization over the native tensor
prime, obtained from the exact localization range. -/
def piecePoint : d.pieceScheme :=
  Classical.choose (show ∃ w : d.pieceScheme, d.pieceToTensor w = d.tensorPoint from by
    have h : d.tensorPoint ∈ (PrimeSpectrum.basicOpen d.e : Set d.tensorScheme) := d.avoids
    rw [← d.pieceToTensor_range] at h
    exact h)

theorem piecePoint_tensor : d.pieceToTensor d.piecePoint = d.tensorPoint :=
  Classical.choose_spec (show ∃ w : d.pieceScheme, d.pieceToTensor w = d.tensorPoint from by
    have h : d.tensorPoint ∈ (PrimeSpectrum.basicOpen d.e : Set d.tensorScheme) := d.avoids
    rw [← d.pieceToTensor_range] at h
    exact h)

theorem piecePoint_base : d.pieceToBase d.piecePoint = d.basePoint := by
  rw [← piece_base_triangle]
  change d.tensorToBase (d.pieceToTensor d.piecePoint) = d.basePoint
  rw [d.piecePoint_tensor, d.tensorPoint_base]

theorem piecePoint_source : d.pieceToSource d.piecePoint = q := by
  change d.tensorToSource (d.pieceToTensor d.piecePoint) = q
  rw [d.piecePoint_tensor, d.tensorPoint_source]

/-- The new base is an actual elementary etale neighborhood of the original
point; its residue map is not supplied as an extra comparison hypothesis. -/
def baseNeighborhood : EtaleNeighborhood (Spec (.of R)) p where
  scheme := d.baseScheme
  point := d.basePoint
  toBase := d.baseMap
  etale_toBase := d.baseMap_etale
  map_point := d.basePoint_map

theorem baseNeighborhood_isElementary : d.baseNeighborhood.IsElementary := by
  rw [EtaleNeighborhood.isElementary_iff]
  exact isIso_residueFieldMap_of_bijective
    (CommRingCat.ofHom (algebraMap R d.baseRing)) d.basePoint p.asIdeal
    (d.basePoint.asIdeal.over_def p.asIdeal) d.residue_bijective

/-- The preimage of the distinguished base point in the actual underlying
scheme point set is a singleton.  This is not a geometric-fiber claim. -/
theorem piece_fiber_unique (w : d.pieceScheme) (hw : d.pieceToBase w = d.basePoint) :
    w = d.piecePoint := by
  let Q : PrimeSpectrum (d.baseRing ⊗[R] S) :=
    PrimeSpectrum.comap (algebraMap _ (Localization.Away d.e)) w
  have hQP : Q.asIdeal.LiesOver d.basePoint.asIdeal := ⟨by
    change d.basePoint.asIdeal = (w.asIdeal.comap
      (algebraMap (d.baseRing ⊗[R] S) (Localization.Away d.e))).comap
        (algebraMap d.baseRing (d.baseRing ⊗[R] S))
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact (congrArg PrimeSpectrum.asIdeal hw).symm⟩
  have heQ : d.e ∉ Q.asIdeal :=
    Ideal.notMem_of_isUnit w.asIdeal (IsLocalization.Away.algebraMap_isUnit d.e)
  have hQ : Q.asIdeal = d.tensorPoint.asIdeal :=
    d.unique_tensor_prime Q.asIdeal Q.isPrime hQP heQ
  apply PrimeSpectrum.localization_comap_injective (Localization.Away d.e) (Submonoid.powers d.e)
  apply PrimeSpectrum.ext
  exact hQ.trans (congrArg PrimeSpectrum.asIdeal d.piecePoint_tensor).symm

end Data

/-- A usable scheme-level finite neighborhood over a general base: an actual
elementary etale base neighborhood, an actual clopen finite block of its tensor
base change, an etale map back to the original source, and the unique lifted
fiber point.  No assertion about all of finite-over-smooth or 057K/057L is made. -/
theorem exists_finite_etale_neighborhood [Algebra.FiniteType R S]
    (p : PrimeSpectrum R) (q : PrimeSpectrum S) [q.asIdeal.LiesOver p.asIdeal]
    [Algebra.QuasiFiniteAt R q.asIdeal] :
    ∃ d : Data R S p q,
      d.baseNeighborhood.IsElementary ∧
      IsFinite d.pieceToBase ∧ Etale d.pieceToSource ∧
      IsOpenImmersion d.pieceToTensor ∧ IsClopen (Set.range d.pieceToTensor) ∧
      IsPullback d.tensorToBase d.tensorToSource d.baseMap
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
      d.pieceToBase d.piecePoint = d.basePoint ∧ d.pieceToSource d.piecePoint = q ∧
      d.pieceToBase ≫ d.baseMap =
        d.pieceToSource ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) ∧
      ∀ w : d.pieceScheme, d.pieceToBase w = d.basePoint → w = d.piecePoint := by
  obtain ⟨d⟩ := nonempty_data R S p q
  exact ⟨d, d.baseNeighborhood_isElementary, d.pieceToBase_isFinite,
    d.pieceToSource_etale, d.pieceToTensor_isOpenImmersion, d.pieceToTensor_isClopen_range,
    d.tensor_square, d.piecePoint_base, d.piecePoint_source, d.over_original_base,
    d.piece_fiber_unique⟩

end CodexAIGC.Stacks.EtaleFiniteNeighborhood431

#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.residueFieldMap_conjugate
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.isIso_residueFieldMap_of_bijective
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.nonempty_data
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.baseMap
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.tensorToBase
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.tensorToSource
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.pieceToTensor
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.pieceToBase
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.pieceToSource
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.baseMap_etale
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.tensor_square
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.tensorToSource_etale
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.pieceToTensor_isOpenImmersion
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.pieceToTensor_range
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.pieceToTensor_isClopen_range
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.pieceToBase_isFinite
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.pieceToSource_etale
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.piece_base_triangle
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.over_original_base
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.basePoint_map
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.tensorPoint_base
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.tensorPoint_source
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.piecePoint
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.piecePoint_tensor
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.piecePoint_base
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.piecePoint_source
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.baseNeighborhood
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.baseNeighborhood_isElementary
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.piece_fiber_unique
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.exists_finite_etale_neighborhood
