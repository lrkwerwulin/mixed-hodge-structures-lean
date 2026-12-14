import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/RelativeProj.lean
SHA-256 f5c28d8560c1dd9763b1cf09fbe2c5d7d14d246fdf20ce51c33b00a4434ed09b
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/RelativeProjGluing.lean
SHA-256 3678e130ac37c615415695b8f0bffbb6b52851e82769fb414beef64da7f6d9d3
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/AffineOpenRestriction.lean
SHA-256 a84052e16b92916a5139858ba66445b6241df37c45251bd2f1d973bb5eb3fd10
-/

noncomputable section

section

open CategoryTheory Limits HomogeneousIdeal HomogeneousLocalization Graded

universe u

namespace AlgebraicGeometry.Proj

section map

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- `Proj.map f hf` depends only on the graded ring homomorphism `f`, not on the proof `hf` of
`ℬ₊ ≤ 𝒜₊.map f`. -/
theorem map_congr {f g : 𝒜 →+*ᵍ ℬ} (h : f = g) (hf : ℬ₊ ≤ 𝒜₊.map f) (hg : ℬ₊ ≤ 𝒜₊.map g) :
    Proj.map f hf = Proj.map g hg := by
  subst h; rfl

/-- Sending a degree-zero element `a` of `𝒜` to the fraction `f a / 1` in `Away ℬ (f s)` can be
done in either order: invert `s` first and then apply `f`, or apply `f` first and then invert
`f s`. -/
theorem awayMap_comp_fromZeroRingHom (f : 𝒜 →+*ᵍ ℬ) (s : A) :
    (Away.map f s).comp (fromZeroRingHom 𝒜 (Submonoid.powers s)) =
      (fromZeroRingHom ℬ (Submonoid.powers (f s))).comp f.gradedZeroRingHom := by
  ext a
  have h1 : fromZeroRingHom 𝒜 (Submonoid.powers s) a =
      HomogeneousLocalization.mk ⟨0, a, 1, one_mem _⟩ := rfl
  have h2 : fromZeroRingHom ℬ (Submonoid.powers (f s)) (f.gradedZeroRingHom a) =
      HomogeneousLocalization.mk ⟨0, ⟨f a, map_mem f a.2⟩, 1, one_mem _⟩ := rfl
  rw [RingHom.comp_apply, RingHom.comp_apply, h1, h2, HomogeneousLocalization.Away.map,
    HomogeneousLocalization.map_mk]
  simp [HomogeneousLocalization.val_mk]

/-- The chart-local form of `AlgebraicGeometry.Proj.map_toSpecZero`: the two composites agree
after restricting along the open immersion `Spec (Away ℬ (f s)) ⟶ Proj ℬ` attached to a
homogeneous `s : A` of positive degree. -/
theorem awayι_map_toSpecZero (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f) {i : ℕ} (hi : 0 < i) (s : A)
    (hs : s ∈ 𝒜 i) :
    awayι ℬ (f s) (map_mem f hs) hi ≫ (Proj.map f hf ≫ toSpecZero 𝒜) =
      awayι ℬ (f s) (map_mem f hs) hi ≫
        (toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom)) := by
  rw [awayι_comp_map_assoc f hf hi s hs, awayι_toSpecZero, ← Category.assoc, awayι_toSpecZero,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, awayMap_comp_fromZeroRingHom]

/-- **`Proj.map` is a morphism over `Spec` of the degree-zero parts.** For a graded ring
homomorphism `f : 𝒜 →+*ᵍ ℬ` whose image contains enough of the irrelevant ideal, the square
formed by `Proj.map f`, the two structure morphisms `Proj.toSpecZero` and `Spec` of the
degree-zero component of `f` commutes. -/
@[reassoc]
theorem map_toSpecZero (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f) :
    Proj.map f hf ≫ toSpecZero 𝒜 =
      toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) :=
  (mapAffineOpenCover f hf).openCover.hom_ext _ _ fun ⟨i, x⟩ ↦
    awayι_map_toSpecZero f hf i.2 (x : A) x.2

end map

section basicOpenZero

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜]

/-- Two opens of `Proj 𝒜` are equal as soon as they have the same preimage in every standard
affine chart `Spec (A_f)₀`, `f` homogeneous of positive degree. -/
theorem opens_eq_of_awayι_preimage_eq {U V : (Proj 𝒜).Opens}
    (h : ∀ {i : ℕ} (hi : 0 < i) (f : A) (hf : f ∈ 𝒜 i),
      awayι 𝒜 f hf hi ⁻¹ᵁ U = awayι 𝒜 f hf hi ⁻¹ᵁ V) : U = V := by
  ext x
  obtain ⟨j, y, rfl⟩ := (affineOpenCover 𝒜).openCover.exists_eq x
  obtain ⟨i, a⟩ := j
  exact congr(y ∈ $(h i.2 (a : A) a.2)).to_iff

/-- The composite `Spec (A_f)₀ ⟶ Proj 𝒜 ⟶ Spec (𝒜 0)` pulls the standard open of a degree-zero
`g` back to the standard open of the fraction `g / 1`. -/
theorem awayι_toSpecZero_preimage_basicOpen (f : A) {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)
    (g : 𝒜 0) :
    (awayι 𝒜 f f_deg hm ≫ toSpecZero 𝒜) ⁻¹ᵁ PrimeSpectrum.basicOpen g =
      PrimeSpectrum.basicOpen (fromZeroRingHom 𝒜 (Submonoid.powers f) g) := by
  rw [awayι_toSpecZero]
  rfl

/-- For `f` homogeneous of degree `m` and `g` of degree zero, the element of `(A_f)₀` that
exhibits `(A_{fg})₀` as a localization of `(A_f)₀` is the `m`-th power of the fraction
`g / 1`. -/
theorem isLocalizationElem_mul_eq_pow (f : A) {m : ℕ} (f_deg : f ∈ 𝒜 m) (g : 𝒜 0)
    (hfg : f * (g : A) ∈ 𝒜 m) :
    Away.isLocalizationElem f_deg hfg = fromZeroRingHom 𝒜 (Submonoid.powers f) g ^ m := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_pow]
  change Localization.mk _ _ = _
  rw [show (fromZeroRingHom 𝒜 (Submonoid.powers f) g).val = Localization.mk (g : A) 1 from rfl,
    Localization.mk_pow, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by push_cast; ring⟩

/-- The standard open `D₊(g)` of a degree-zero `g`, read in the chart `Spec (A_f)₀`, is the
standard open of the fraction `g / 1`. -/
theorem awayι_preimage_basicOpen_zero (f : A) {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m) (g : 𝒜 0) :
    awayι 𝒜 f f_deg hm ⁻¹ᵁ basicOpen 𝒜 (g : A) =
      PrimeSpectrum.basicOpen (fromZeroRingHom 𝒜 (Submonoid.powers f) g) := by
  have hfg : f * (g : A) ∈ 𝒜 m := by simpa using SetLike.mul_mem_graded f_deg g.2
  have h1 : awayι 𝒜 f f_deg hm ⁻¹ᵁ basicOpen 𝒜 (f * (g : A)) =
      awayι 𝒜 f f_deg hm ⁻¹ᵁ basicOpen 𝒜 (g : A) := by
    rw [basicOpen_mul, Scheme.Hom.preimage_inf, ← opensRange_awayι 𝒜 f f_deg hm,
      Scheme.Hom.preimage_opensRange, top_inf_eq]
  rw [← h1, awayι_preimage_basicOpen 𝒜 f_deg hm hfg hm, isLocalizationElem_mul_eq_pow 𝒜 f f_deg g,
    PrimeSpectrum.basicOpen_pow _ m hm]

/-- **The part of `Proj 𝒜` over a standard open of the base is a standard open.** For `g` in the
degree-zero part of `𝒜`, the preimage of `D(g) ⊆ Spec (𝒜 0)` under the structure morphism
`Proj.toSpecZero` is the standard open `D₊(g)` of `Proj 𝒜`. -/
theorem toSpecZero_preimage_basicOpen (g : 𝒜 0) :
    toSpecZero 𝒜 ⁻¹ᵁ PrimeSpectrum.basicOpen g = basicOpen 𝒜 (g : A) :=
  opens_eq_of_awayι_preimage_eq 𝒜 fun hi f hf ↦
    (awayι_toSpecZero_preimage_basicOpen 𝒜 f hf hi g).trans
      (awayι_preimage_basicOpen_zero 𝒜 f hf hi g).symm

end basicOpenZero

end AlgebraicGeometry.Proj

end

section

open CategoryTheory Limits AlgebraicGeometry HomogeneousIdeal Graded

universe u

namespace CodexAIGC.Stacks.RelativeProj

variable {S : Scheme.{u}} {A σ : S.affineOpens → Type u} [∀ U, CommRing (A U)]
  [∀ U, SetLike (σ U) (A U)] [∀ U, AddSubgroupClass (σ U) (A U)]
  (𝒜 : ∀ U, ℕ → σ U) [∀ U, GradedRing (𝒜 U)]

/-- A member of `S.affineOpens` is an affine open. The membership proof and the predicate are the
same statement, but only this spelling has the predicate as its type, which is what the lemmas
about `IsAffineOpen.isoSpec` need in order to rewrite. -/
theorem isAffineOpen (U : S.affineOpens) : IsAffineOpen (U : S.Opens) := U.2

/-- The structure morphism `Proj (𝒜 U) ⟶ U` of the chart over an affine open `U`: the structure
morphism of `Proj` to `Spec` of its degree-zero part, followed by `Spec` of the identification
`b` of that degree-zero part with the sections over `U`, followed by the affine identification of
`U` with `Spec Γ(S, U)`. -/
def chartToOpen (U : S.affineOpens) (b : Γ(S, U.1) ⟶ CommRingCat.of (𝒜 U 0)) :
    Proj (𝒜 U) ⟶ U.1.toScheme :=
  Proj.toSpecZero (𝒜 U) ≫ Spec.map b ≫ (isAffineOpen U).isoSpec.inv

/-- For affine opens `U ≤ V` of a scheme, the inclusion `U ⟶ V` is `Spec` of the restriction map
`Γ(S, V) ⟶ Γ(S, U)` read through the identifications of `U` and `V` with the spectra of their
rings of sections. -/
theorem isoSpec_inv_homOfLE {U V : S.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ V) :
    hU.isoSpec.inv ≫ S.homOfLE h = Spec.map (S.presheaf.map (homOfLE h).op) ≫ hV.isoSpec.inv := by
  rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
    IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.isoSpec_inv_ι,
    IsAffineOpen.map_fromSpec hV hU (homOfLE h).op]

/-- The local data a relative `Proj` is glued from: a graded ring for every affine open of the
base, an identification of its degree-zero part with the sections of the base, and restriction
maps along inclusions of affine opens which are open immersions on `Proj` with the expected
image.

The fields `restrict_id` and `restrict_comp` make the restrictions functorial, `base_restrict`
makes them compatible with the degree-zero identifications, and `isOpenImmersion_map` together
with `opensRange_map` say that `Proj (𝒜 U)` is the preimage of `U` in `Proj (𝒜 V)`. -/
structure Data where
  /-- The identification of the degree-zero part of `𝒜 U` with the sections of `S` over `U`. -/
  base (U : S.affineOpens) : Γ(S, U.1) ⟶ CommRingCat.of (𝒜 U 0)
  /-- The restriction map of graded rings along an inclusion of affine opens. -/
  restrict {U V : S.affineOpens} (h : U ≤ V) : 𝒜 V →+*ᵍ 𝒜 U
  /-- The irrelevant ideal of `𝒜 U` is covered by that of `𝒜 V`, so that `Proj.map` applies. -/
  irrelevant_le {U V : S.affineOpens} (h : U ≤ V) : (𝒜 U)₊ ≤ ((𝒜 V)₊).map (restrict h)
  /-- Restricting along the identity is the identity. -/
  restrict_id (U : S.affineOpens) : restrict (le_refl U) = GradedRingHom.id (𝒜 U)
  /-- Restriction is functorial. -/
  restrict_comp {U V W : S.affineOpens} (hUV : U ≤ V) (hVW : V ≤ W) :
    restrict (hUV.trans hVW) = (restrict hUV).comp (restrict hVW)
  /-- Restriction is compatible with the degree-zero identifications. -/
  base_restrict {U V : S.affineOpens} (h : U ≤ V) :
    S.presheaf.map (homOfLE h).op ≫ base U =
      base V ≫ CommRingCat.ofHom (restrict h).gradedZeroRingHom
  /-- `Proj (𝒜 U)` is an open subscheme of `Proj (𝒜 V)`. -/
  isOpenImmersion_map {U V : S.affineOpens} (h : U ≤ V) :
    IsOpenImmersion (Proj.map (restrict h) (irrelevant_le h))
  /-- That open subscheme is the preimage of `U`. -/
  opensRange_map {U V : S.affineOpens} (h : U ≤ V) :
    chartToOpen 𝒜 V (base V) ⁻¹ᵁ (S.homOfLE h).opensRange =
      (Proj.map (restrict h) (irrelevant_le h)).opensRange

namespace Data

variable {𝒜} (d : Data 𝒜)

/-- The comparison morphism `Proj (𝒜 U) ⟶ Proj (𝒜 V)` attached to an inclusion `U ≤ V` of affine
opens of the base. -/
abbrev map {U V : S.affineOpens} (h : U ≤ V) : Proj (𝒜 U) ⟶ Proj (𝒜 V) :=
  Proj.map (d.restrict h) (d.irrelevant_le h)

/-- **The chart morphisms are morphisms over the base.** -/
theorem commSq {U V : S.affineOpens} (h : U ≤ V) :
    d.map h ≫ chartToOpen 𝒜 V (d.base V) = chartToOpen 𝒜 U (d.base U) ≫ S.homOfLE h := by
  rw [chartToOpen, chartToOpen, Proj.map_toSpecZero_assoc, Category.assoc, Category.assoc,
    isoSpec_inv_homOfLE (isAffineOpen U) (isAffineOpen V) h, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc]
  exact congrArg
    (fun k ↦ Proj.toSpecZero (𝒜 U) ≫ Spec.map k ≫ (isAffineOpen V).isoSpec.inv)
    (d.base_restrict h).symm

/-- **The chart squares are cartesian.** This is the equifibered condition that the relative
gluing lemma asks for; it follows from the two topological hypotheses of `Data` by
`AlgebraicGeometry.IsOpenImmersion.isPullback`. -/
theorem isPullback {U V : S.affineOpens} (h : U ≤ V) :
    IsPullback (d.map h) (chartToOpen 𝒜 U (d.base U)) (chartToOpen 𝒜 V (d.base V))
      (S.homOfLE h) :=
  have := d.isOpenImmersion_map h
  (IsOpenImmersion.isPullback (chartToOpen 𝒜 U (d.base U)) (d.map h) (S.homOfLE h)
    (chartToOpen 𝒜 V (d.base V)) (d.commSq h) (d.opensRange_map h)).flip

/-- The diagram of charts: the affine opens of `S`, ordered by inclusion, sent to the `Proj` of
the corresponding graded ring. -/
def functor : S.affineOpens ⥤ Scheme.{u} where
  obj U := Proj (𝒜 U)
  map {_ _} h := d.map (leOfHom h)
  map_id U := (Proj.map_congr (d.restrict_id U) (d.irrelevant_le _) (by simp)).trans Proj.map_id
  map_comp {_ _ _} f g :=
    (Proj.map_congr (d.restrict_comp (leOfHom f) (leOfHom g)) (d.irrelevant_le _)
        (irrelevant_le_map_comp (d.irrelevant_le (leOfHom g))
          (d.irrelevant_le (leOfHom f)))).trans (Proj.map_comp _ _ _ _)

/-- The chart structure morphisms, as a natural transformation from the diagram of charts to the
diagram of affine opens of the base. -/
def natTrans : d.functor ⟶ S.directedAffineCover.functorOfLocallyDirected where
  app U := chartToOpen 𝒜 U (d.base U)
  naturality _ _ h := d.commSq (leOfHom h)

/-- The relative gluing datum over the locally directed cover of `S` by all of its affine
opens. -/
def gluingData : Scheme.Cover.RelativeGluingData S.directedAffineCover where
  functor := d.functor
  natTrans := d.natTrans
  equifibered _ _ h := d.isPullback (leOfHom h)

/-- **The relative `Proj` of the family `𝒜`:** the scheme obtained by gluing the charts
`Proj (𝒜 U)` along the affine opens of `S`. -/
def relativeProj : Scheme.{u} := d.gluingData.glued

/-- The structure morphism of the relative `Proj` to its base. -/
def toBase : d.relativeProj ⟶ S := d.gluingData.toBase

/-- The chart over an affine open `U` of the base, as a morphism into the relative `Proj`. -/
def chartι (U : S.affineOpens) : Proj (𝒜 U) ⟶ d.relativeProj :=
  colimit.ι d.gluingData.functor U

/-- **The chart over `U` is the preimage of `U` in the relative `Proj`.** This is the defining
property of a relative `Proj`: it is a scheme over `S` whose restriction to each affine open `U`
of the base is `Proj (𝒜 U)`. -/
theorem isPullback_chartι (U : S.affineOpens) :
    IsPullback (chartToOpen 𝒜 U (d.base U)) (d.chartι U) U.1.ι d.toBase :=
  d.gluingData.isPullback_natTrans_ι_toBase U

/-- The chart over an affine open of the base is an open immersion into the relative `Proj`. -/
instance isOpenImmersion_chartι (U : S.affineOpens) : IsOpenImmersion (d.chartι U) :=
  MorphismProperty.of_isPullback (d.isPullback_chartι U) inferInstance

/-- The relative `Proj` is canonically a scheme over the base. -/
instance over : d.relativeProj.CanonicallyOver S where
  hom := d.toBase

/-- The chart over `U` is the preimage of `U`, as an open subset of the relative `Proj`. -/
theorem toBase_preimage_coe (U : S.affineOpens) :
    d.toBase ⁻¹ᵁ (U : S.Opens) = (d.chartι U).opensRange := by
  rw [← Scheme.Opens.opensRange_ι (U : S.Opens)]
  exact d.gluingData.toBase_preimage_eq_opensRange_ι U

/-- The charts cover the relative `Proj`. -/
theorem iSup_opensRange_chartι : ⨆ U : S.affineOpens, (d.chartι U).opensRange = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
  obtain ⟨U, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective d.gluingData.functor x
  exact ⟨U, y, rfl⟩

/-- The structure morphism of the relative `Proj` restricts on each chart to the chart's own
structure morphism. -/
@[reassoc]
theorem chartι_toBase (U : S.affineOpens) :
    d.chartι U ≫ d.toBase = chartToOpen 𝒜 U (d.base U) ≫ U.1.ι :=
  ((d.isPullback_chartι U).w).symm

end Data

end CodexAIGC.Stacks.RelativeProj

end

section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {U V : S.Opens}

/-- **`Spec` of the restriction map between two affine opens is an open immersion.** The square
`CodexAIGC.Stacks.RelativeProj.isoSpec_inv_homOfLE` identifies that morphism, up to the affine
identifications of `U` and `V`, with the inclusion `U ⟶ V` of open subschemes. -/
theorem isOpenImmersion_Spec_map_presheaf_map (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ V) : IsOpenImmersion (Spec.map (S.presheaf.map (homOfLE h).op)) := by
  have hcomp : IsOpenImmersion
      (Spec.map (S.presheaf.map (homOfLE h).op) ≫ hV.isoSpec.inv) := by
    rw [← CodexAIGC.Stacks.RelativeProj.isoSpec_inv_homOfLE hU hV h]
    infer_instance
  rwa [MorphismProperty.cancel_right_of_respectsIso (P := @IsOpenImmersion)] at hcomp

/-- **The restriction map between two affine opens is flat.** An open immersion is flat, and
`Spec` of the restriction map is an open immersion. -/
theorem flat_presheaf_map_of_isAffineOpen (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ V) : (S.presheaf.map (homOfLE h).op).hom.Flat := by
  have := isOpenImmersion_Spec_map_presheaf_map hU hV h
  exact HasRingHomProperty.Spec_iff (P := @Flat).mp inferInstance

end AlgebraicGeometry.Scheme

end

#print axioms CodexAIGC.Stacks.RelativeProj.Data.relativeProj
#print axioms CodexAIGC.Stacks.RelativeProj.Data.isPullback_chartι
#print axioms CodexAIGC.Stacks.RelativeProj.Data.iSup_opensRange_chartι
#print axioms CodexAIGC.Stacks.RelativeProj.Data.chartι_toBase
#print axioms AlgebraicGeometry.Proj.map_toSpecZero
#print axioms AlgebraicGeometry.Proj.toSpecZero_preimage_basicOpen
#print axioms AlgebraicGeometry.Scheme.flat_presheaf_map_of_isAffineOpen
