import CodexAIGCStacksAwayBaseChange

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/ProjChartSquare.lean
SHA-256 dc09c2bcbac71eb9ded125f19350bd48261ef9bd3174c889f3ff92ec9d2f0ba9
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/ProjBaseChangeGlobal.lean
SHA-256 48c02b398ff9b5191b9c37bf1a320ee136f017b932d28baf3826e9ffedee13aa
-/

noncomputable section

section

open CategoryTheory AlgebraicGeometry TensorProduct HomogeneousLocalization CommRingCat

universe u

namespace CodexAIGC.Stacks.ProjBaseChange

/-! ### The structure map of a chart factors through the degree-zero part -/

section Factor

variable {R₀ A₀ : Type u} [CommRing R₀] [CommRing A₀] [Algebra R₀ A₀]
  (𝒜₀ : ℕ → Submodule R₀ A₀) [GradedRing 𝒜₀] (x : Submonoid A₀)

/-- The structure map of a chart over the base ring factors through the degree-zero part. This is
how the vertical composites of the three-row diagram below are recognised. -/
theorem Spec_map_fromZeroRingHom_comp :
    Spec.map (ofHom (fromZeroRingHom 𝒜₀ x)) ≫ Spec.map (ofHom (algebraMap R₀ ↥(𝒜₀ 0))) =
      Spec.map (ofHom (algebraMap R₀ (HomogeneousLocalization 𝒜₀ x))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

end Factor

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S]

/-! ### The degree-zero part of the base change -/

section Zero

/-- The `R`-algebra structure on the degree-zero part of the base-changed grading obtained from
its `S`-algebra structure along `R → S`. It is a `local instance` and no statement of this file
mentions it. -/
@[instance_reducible]
def zeroAlgebraBase : Algebra R ↥(grading 𝒜 S 0) :=
  ((algebraMap S ↥(grading 𝒜 S 0)).comp (algebraMap R S)).toAlgebra

attribute [local instance] zeroAlgebraBase

/-- The degree-zero component of `CodexAIGC.Stacks.ProjBaseChange.includeRight` is a homomorphism of
`R`-algebras: it sends the image of a scalar `r` to `1 ⊗ₜ r`, which is the image of `r` under the
structure map of the base change. -/
def includeZeroₐ : ↥(𝒜 0) →ₐ[R] ↥(grading 𝒜 S 0) where
  __ := (includeRight 𝒜 S).gradedZeroRingHom
  commutes' r := by
    refine Subtype.ext ?_
    change (1 : S) ⊗ₜ[R] algebraMap R A r = algebraMap S (S ⊗[R] A) (algebraMap R S r)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      Algebra.algebraMap_eq_smul_one (R := R) (A := S), Algebra.algebraMap_eq_smul_one (R := R),
      TensorProduct.smul_tmul]

/-- The structure map of the degree-zero part of the base change over `S`, read as a homomorphism
of `R`-algebras. -/
def toZeroₐ : S →ₐ[R] ↥(grading 𝒜 S 0) where
  __ := algebraMap S ↥(grading 𝒜 S 0)
  commutes' _ := rfl

/-- **The comparison homomorphism on degree-zero parts.** -/
def zeroBaseChange : S ⊗[R] ↥(𝒜 0) →+* ↥(grading 𝒜 S 0) :=
  (Algebra.TensorProduct.productMap (toZeroₐ 𝒜 S) (includeZeroₐ 𝒜 S)).toRingHom

/-- The comparison homomorphism on degree-zero parts is `Submodule.toBaseChange`, which is where
its bijectivity comes from. -/
theorem zeroBaseChange_eq_toBaseChange (u : S ⊗[R] ↥(𝒜 0)) :
    zeroBaseChange 𝒜 S u = (𝒜 0).toBaseChange S u := by
  induction u with
  | zero => simp
  | tmul s y =>
      refine Subtype.ext ?_
      rw [Submodule.coe_toBaseChange_tmul]
      change ((s ⊗ₜ[R] (1 : A)) * ((1 : S) ⊗ₜ[R] (y : A)) : S ⊗[R] A) = s ⊗ₜ[R] (y : A)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

/-- **The degree-zero part of the base change is the base change of the degree-zero part.** -/
theorem zeroBaseChange_bijective : Function.Bijective (zeroBaseChange 𝒜 S) := by
  have h : (zeroBaseChange 𝒜 S : S ⊗[R] ↥(𝒜 0) → ↥(grading 𝒜 S 0)) = (𝒜 0).toBaseChange S :=
    funext (zeroBaseChange_eq_toBaseChange 𝒜 S)
  rw [h]
  exact DirectSum.toBaseChange_bijective 𝒜 0

/-- **The degree-zero part of the base change is the base change of the degree-zero part,** as a
ring isomorphism. -/
def zeroBaseChangeEquiv : S ⊗[R] ↥(𝒜 0) ≃+* ↥(grading 𝒜 S 0) :=
  RingEquiv.ofBijective (zeroBaseChange 𝒜 S) (zeroBaseChange_bijective 𝒜 S)

/-- **The degree-zero parts form a pushout square of rings.** -/
theorem isPushout_gradedZeroRingHom :
    IsPushout (ofHom (algebraMap R S)) (ofHom (algebraMap R ↥(𝒜 0)))
      (ofHom (algebraMap S ↥(grading 𝒜 S 0)))
      (ofHom (includeRight 𝒜 S).gradedZeroRingHom) := by
  refine (CommRingCat.isPushout_tensorProduct R S ↥(𝒜 0)).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (zeroBaseChangeEquiv 𝒜 S).toCommRingCatIso (by simp) (by simp) ?_ ?_
  all_goals
    rw [Iso.refl_hom, Category.id_comp]
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
  · change zeroBaseChange 𝒜 S (x ⊗ₜ[R] 1) = _
    simp [zeroBaseChange, toZeroₐ]
  · change zeroBaseChange 𝒜 S (1 ⊗ₜ[R] x) = _
    simp [zeroBaseChange, includeZeroₐ]

/-- **The degree-zero base-change square of affine schemes is cartesian.** -/
theorem isPullback_Spec_gradedZeroRingHom :
    IsPullback (Spec.map (ofHom (includeRight 𝒜 S).gradedZeroRingHom))
      (Spec.map (ofHom (algebraMap S ↥(grading 𝒜 S 0))))
      (Spec.map (ofHom (algebraMap R ↥(𝒜 0)))) (Spec.map (ofHom (algebraMap R S))) :=
  (AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_gradedZeroRingHom 𝒜 S)).flip

end Zero

/-! ### The chart square over the degree-zero part -/

section Chart

variable {d : ℕ} {a : A}

attribute [local instance] chartAlgebraBase zeroAlgebraBase

/-- **The chart-level form of Stacks tag 01NO.** The standard affine chart of
`Proj (S ⊗[R] A)` attached to `1 ⊗ₜ a` is the fibre product of the standard affine chart of
`Proj A` attached to `a` with `Spec` of the degree-zero part of the base-changed grading, over
`Spec (𝒜 0)`. -/
theorem isPullback_Spec_awayMap_toZero (ha : a ∈ 𝒜 d) :
    IsPullback (Spec.map (ofHom (awayMap 𝒜 S a)))
      (Spec.map (ofHom (fromZeroRingHom (grading 𝒜 S)
        (Submonoid.powers ((1 : S) ⊗ₜ[R] a)))))
      (Spec.map (ofHom (fromZeroRingHom 𝒜 (Submonoid.powers a))))
      (Spec.map (ofHom (includeRight 𝒜 S).gradedZeroRingHom)) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_Spec_gradedZeroRingHom 𝒜 S)
  · rw [Spec_map_fromZeroRingHom_comp (grading 𝒜 S) (Submonoid.powers ((1 : S) ⊗ₜ[R] a)),
      Spec_map_fromZeroRingHom_comp 𝒜 (Submonoid.powers a)]
    exact (isPullback_Spec_awayMap 𝒜 S ha).flip
  · rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (ofHom f))
      (AlgebraicGeometry.Proj.awayMap_comp_fromZeroRingHom (includeRight 𝒜 S) a)

end Chart

end CodexAIGC.Stacks.ProjBaseChange

end

section

open CategoryTheory Limits AlgebraicGeometry TensorProduct HomogeneousIdeal
open HomogeneousLocalization Graded CommRingCat

universe u

namespace AlgebraicGeometry.Proj

/-! ### The chart of `Proj ℬ` over a chart of `Proj 𝒜` -/

section Chart

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- **The standard affine chart of `Proj ℬ` is the fibre product of the corresponding chart of
`Proj 𝒜` with `Proj ℬ`.** For `s : A` homogeneous of positive degree, the square formed by
`Spec (Away ℬ (f s)) ⟶ Spec (Away 𝒜 s)`, the two chart immersions and `Proj.map f` is cartesian.
This is the statement that `D₊(f s)` is the preimage of `D₊(s)` under `Proj.map f`, in the form
needed to check a statement about `Proj.map f` chart by chart. -/
theorem isPullback_awayι_map (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f) {i : ℕ} (hi : 0 < i) (s : A)
    (hs : s ∈ 𝒜 i) :
    IsPullback (Spec.map (ofHom (Away.map f s))) (awayι ℬ (f s) (map_mem f hs) hi)
      (awayι 𝒜 s hs hi) (Proj.map f hf) :=
  IsOpenImmersion.isPullback _ _ _ _ (awayι_comp_map f hf hi s hs) <| by
    rw [opensRange_awayι, opensRange_awayι]
    exact map_preimage_basicOpen f hf s

end Chart

/-! ### `Proj` of an isomorphism of graded rings -/

section IsIso

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- If `f.comp g` is the identity then `Proj.map f` followed by `Proj.map g` is the identity. -/
private theorem map_comp_map_eq_id {f : 𝒜 →+*ᵍ ℬ} (hf : ℬ₊ ≤ 𝒜₊.map f) {g : ℬ →+*ᵍ 𝒜}
    (hg : 𝒜₊ ≤ ℬ₊.map g) (h : f.comp g = GradedRingHom.id ℬ) :
    Proj.map f hf ≫ Proj.map g hg = 𝟙 _ := by
  rw [← map_comp g f hg hf]
  exact (map_congr h _ (by simp)).trans map_id

/-- **A graded ring homomorphism with a two-sided graded inverse induces an isomorphism of
projective spectra.** Mathlib's `AlgebraicGeometry.Proj.map_comp` and
`AlgebraicGeometry.Proj.map_id` make `Proj.map` a functor, so this is functoriality applied to an
isomorphism; the inverse is given as data because Mathlib has no bundled isomorphism of graded
rings. -/
theorem isIso_map {f : 𝒜 →+*ᵍ ℬ} (hf : ℬ₊ ≤ 𝒜₊.map f) {g : ℬ →+*ᵍ 𝒜} (hg : 𝒜₊ ≤ ℬ₊.map g)
    (hfg : g.comp f = GradedRingHom.id 𝒜) (hgf : f.comp g = GradedRingHom.id ℬ) :
    IsIso (Proj.map f hf) := by
  exact ⟨Proj.map g hg, map_comp_map_eq_id hf hg hgf, map_comp_map_eq_id hg hf hfg⟩

end IsIso

/-! ### Ranges in a cartesian square along an open immersion -/

section OpensRange

/-- In a cartesian square whose bottom edge `iV` is an open immersion, the image of the left edge
`iU` is the preimage of the image of `iV`. This is the converse of the second hypothesis of
`AlgebraicGeometry.IsOpenImmersion.isPullback`, which builds a cartesian square out of exactly
that equality. The instance `IsOpenImmersion iU` is not a real hypothesis — it follows from the
square by `CategoryTheory.MorphismProperty.of_isPullback` — but it is needed to form
`Scheme.Hom.opensRange iU` in the statement. -/
theorem opensRange_eq_preimage_of_isPullback {X Y U V : Scheme.{u}} {g : X ⟶ Y} {f' : U ⟶ V}
    {iU : U ⟶ X} {iV : V ⟶ Y} [IsOpenImmersion iV] [IsOpenImmersion iU]
    (H : IsPullback f' iU iV g) : iU.opensRange = g ⁻¹ᵁ iV.opensRange := by
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H ⊤
  rwa [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange] at h

end OpensRange

end AlgebraicGeometry.Proj

namespace CodexAIGC.Stacks.ProjBaseChange

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S]

/-! ### The base-change square over the degree-zero parts -/

/-- **The base-changed chart is the chart of `Proj A` pulled back along
`CodexAIGC.Stacks.ProjBaseChange.map`.** This is `AlgebraicGeometry.Proj.isPullback_awayι_map` for the
base-change homomorphism, written with the base change's own notation. -/
theorem isPullback_awayι_map {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) (hd : 0 < d) :
    IsPullback (Spec.map (ofHom (awayMap 𝒜 S a)))
      (Proj.awayι (grading 𝒜 S) ((1 : S) ⊗ₜ[R] a) (tmul_one_mem 𝒜 S ha) hd)
      (Proj.awayι 𝒜 a ha hd) (map 𝒜 S) :=
  Proj.isPullback_awayι_map (includeRight 𝒜 S) (irrelevant_le_map 𝒜 S) hd a ha

/-- The chart-local form of `CodexAIGC.Stacks.ProjBaseChange.isPullback_map_toSpecZero`, stated for the
categorical pullback of `CodexAIGC.Stacks.ProjBaseChange.map` along a chart immersion of `Proj A`. This is
the shape that `AlgebraicGeometry.Scheme.isPullback_of_openCover` asks for; it is obtained from
the chart-level base-change square by transporting along the identification of that categorical
pullback with the base-changed chart. -/
theorem isPullback_pullbackSnd_awayι {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) (hd : 0 < d) :
    IsPullback (pullback.snd (map 𝒜 S) (Proj.awayι 𝒜 a ha hd))
      (pullback.fst (map 𝒜 S) (Proj.awayι 𝒜 a ha hd) ≫ Proj.toSpecZero (grading 𝒜 S))
      (Proj.awayι 𝒜 a ha hd ≫ Proj.toSpecZero 𝒜)
      (Spec.map (ofHom (includeRight 𝒜 S).gradedZeroRingHom)) := by
  have hC := (isPullback_awayι_map 𝒜 S ha hd).flip
  refine (isPullback_Spec_awayMap_toZero 𝒜 S ha).of_iso hC.isoPullback (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    exact hC.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom, Category.comp_id]
    rw [← Category.assoc, hC.isoPullback_hom_fst, Proj.awayι_toSpecZero]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rw [Proj.awayι_toSpecZero]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- **The base-change square of projective spectra over the degree-zero parts is cartesian.**
`Proj (S ⊗[R] A)` is the fibre product of `Proj A` with `Spec` of the degree-zero part of the
base-changed grading over `Spec (𝒜 0)`. -/
theorem isPullback_map_toSpecZero :
    IsPullback (map 𝒜 S) (Proj.toSpecZero (grading 𝒜 S)) (Proj.toSpecZero 𝒜)
      (Spec.map (ofHom (includeRight 𝒜 S).gradedZeroRingHom)) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Proj.affineOpenCover 𝒜).openCover fun j ↦ ?_
  obtain ⟨i, a⟩ := j
  exact isPullback_pullbackSnd_awayι 𝒜 S a.2 i.2

/-! ### The base-change square over the base rings -/

/-- **`Proj` commutes with base change.** For a graded `R`-algebra `A` and an `R`-algebra `S`, the
square formed by `Proj (S ⊗[R] A) ⟶ Proj A` and the two structure morphisms to `Spec S` and
`Spec R` is cartesian.

This is the special case of the fibre-product square of Stacks tag 01N2 part (2) in which `B` is
the tensor product `S ⊗[R] A` itself and `ψ` the canonical inclusion `A → S ⊗[R] A`. The tag
states it for any `B` carrying an identification `B = S ⊗[R] A`, which is
`CodexAIGC.Stacks.ProjBaseChange.isPullback_map_of_baseChange`; part (1) of the tag is
`CodexAIGC.Stacks.ProjBaseChange.irrelevant_le_map`. -/
theorem isPullback_map_Spec :
    IsPullback (map 𝒜 S)
      (Proj.toSpecZero (grading 𝒜 S) ≫ Spec.map (ofHom (algebraMap S ↥(grading 𝒜 S 0))))
      (Proj.toSpecZero 𝒜 ≫ Spec.map (ofHom (algebraMap R ↥(𝒜 0))))
      (Spec.map (ofHom (algebraMap R S))) :=
  (isPullback_map_toSpecZero 𝒜 S).paste_vert (isPullback_Spec_gradedZeroRingHom 𝒜 S)

/-- The structure map `R → 𝒜 0` of the degree-zero part of a graded `R`-algebra is the
degree-zero projection of the structure map `R → A`: a scalar lands in degree zero, so projecting
it there changes nothing. -/
theorem projZeroRingHom'_comp_algebraMap :
    (GradedRing.projZeroRingHom' 𝒜).comp (algebraMap R A) = algebraMap R ↥(𝒜 0) :=
  RingHom.ext fun r ↦ by
    rw [RingHom.comp_apply,
      show algebraMap R A r = ((algebraMap R ↥(𝒜 0) r : ↥(𝒜 0)) : A) from rfl,
      GradedRing.projZeroRingHom'_apply_coe]

/-- `CodexAIGC.Stacks.ProjBaseChange.isPullback_map_Spec` with the structure morphism `Proj A ⟶ Spec R`
written through the degree-zero projection `A → 𝒜 0` rather than through the structure map
`R → 𝒜 0`. The two agree by `CodexAIGC.Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap`; this is the
spelling in which the statement of tag 01N2 is phrased. -/
theorem isPullback_map_Spec_projZeroRingHom :
    IsPullback (map 𝒜 S)
      (Proj.toSpecZero (grading 𝒜 S) ≫ Spec.map (ofHom (algebraMap S ↥(grading 𝒜 S 0))))
      (Proj.toSpecZero 𝒜 ≫
        Spec.map (ofHom ((GradedRing.projZeroRingHom' 𝒜).comp (algebraMap R A))))
      (Spec.map (ofHom (algebraMap R S))) :=
  projZeroRingHom'_comp_algebraMap 𝒜 ▸ isPullback_map_Spec 𝒜 S

/-! ### The open-immersion case -/

section OpenImmersion

variable [IsOpenImmersion (Spec.map (ofHom (algebraMap R S)))]

/-- **The base change of `Proj` along an open immersion of affine bases is an open immersion.**
If `Spec S ⟶ Spec R` is an open immersion — for instance if `S` is a localization of `R` at one
element, or more generally if `Spec S` is an affine open of `Spec R` — then so is
`Proj (S ⊗[R] A) ⟶ Proj A`. -/
instance isOpenImmersion_map : IsOpenImmersion (map 𝒜 S) :=
  MorphismProperty.of_isPullback (isPullback_map_Spec 𝒜 S).flip inferInstance

/-- **The image of the base change of `Proj` along an open immersion of affine bases.** The open
subscheme `Proj (S ⊗[R] A)` of `Proj A` is the preimage of the open subscheme `Spec S` of
`Spec R` under the structure morphism `Proj A ⟶ Spec R`. Together with
`CodexAIGC.Stacks.ProjBaseChange.isOpenImmersion_map` this is the form of the base-change statement that
`CodexAIGC.Stacks.RelativeProj.Data` asks for. -/
theorem opensRange_map :
    (map 𝒜 S).opensRange =
      (Proj.toSpecZero 𝒜 ≫ Spec.map (ofHom (algebraMap R ↥(𝒜 0)))) ⁻¹ᵁ
        (Spec.map (ofHom (algebraMap R S))).opensRange :=
  Proj.opensRange_eq_preimage_of_isPullback (isPullback_map_Spec 𝒜 S).flip

end OpenImmersion

/-! ### The form `CodexAIGC.Stacks.RelativeProj.Data` asks for -/

section Transport

variable {B τ : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ}
  [GradedRing ℬ] {f : 𝒜 →+*ᵍ ℬ} (hf : ℬ₊ ≤ 𝒜₊.map f) {e : grading 𝒜 S →+*ᵍ ℬ}
  (he : ℬ₊ ≤ (grading 𝒜 S)₊.map e) {e' : ℬ →+*ᵍ grading 𝒜 S}
  (he' : (grading 𝒜 S)₊ ≤ ℬ₊.map e')
  (hee' : e'.comp e = GradedRingHom.id (grading 𝒜 S)) (he'e : e.comp e' = GradedRingHom.id ℬ)
  (hfe : f = e.comp (includeRight 𝒜 S))

include hfe in
/-- A graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ` that factors as the base change `𝒜 → S ⊗[R] 𝒜`
followed by a graded isomorphism `S ⊗[R] 𝒜 ≅ ℬ` induces on projective spectra the base-change
morphism of `CodexAIGC.Stacks.ProjBaseChange.map` preceded by an isomorphism. -/
theorem map_eq_comp_of_baseChange : Proj.map f hf = Proj.map e he ≫ map 𝒜 S := by
  refine (Proj.map_congr hfe hf
    (irrelevant_le_map_comp (irrelevant_le_map 𝒜 S) he)).trans ?_
  exact Proj.map_comp (includeRight 𝒜 S) e (irrelevant_le_map 𝒜 S) he

include he he' hee' he'e hfe in
/-- **Stacks Project, Tag 01N2, part (2).** If `ℬ` is isomorphic, as a graded ring, to the base
change `S ⊗[R] 𝒜`, compatibly with `f` — the tag's identification `B = R' ⊗_R A` — then the
square formed by `Proj ℬ ⟶ Proj 𝒜` and the structure morphisms to `Spec S` and `Spec R` is
cartesian.
The structure morphism of `Proj ℬ` is written through the isomorphism, since nothing identifies
the degree-zero part of `ℬ` with `S` intrinsically. -/
theorem isPullback_map_of_baseChange :
    IsPullback (Proj.map f hf)
      (Proj.map e he ≫ Proj.toSpecZero (grading 𝒜 S) ≫
        Spec.map (ofHom (algebraMap S ↥(grading 𝒜 S 0))))
      (Proj.toSpecZero 𝒜 ≫ Spec.map (ofHom (algebraMap R ↥(𝒜 0))))
      (Spec.map (ofHom (algebraMap R S))) := by
  have hiso := Proj.isIso_map he he' hee' he'e
  have hcomp := map_eq_comp_of_baseChange 𝒜 S hf he hfe
  refine (isPullback_map_Spec 𝒜 S).of_iso (asIso (Proj.map e he)).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [hcomp]
  · simp
  · simp
  · simp

variable [IsOpenImmersion (Spec.map (ofHom (algebraMap R S)))]

include he he' hee' he'e hfe in
/-- **The first of the two hypotheses `CodexAIGC.Stacks.RelativeProj.Data` asks for.** If `ℬ` is a graded
ring isomorphic to the base change `S ⊗[R] 𝒜` under the given homomorphism `f`, and
`Spec S ⟶ Spec R` is an open immersion, then `Proj ℬ ⟶ Proj 𝒜` is an open immersion. -/
theorem isOpenImmersion_map_of_baseChange : IsOpenImmersion (Proj.map f hf) :=
  MorphismProperty.of_isPullback
    (isPullback_map_of_baseChange 𝒜 S hf he he' hee' he'e hfe).flip inferInstance

include he he' hee' he'e hfe in
/-- **The second of the two hypotheses `CodexAIGC.Stacks.RelativeProj.Data` asks for.** With the
hypotheses of `CodexAIGC.Stacks.ProjBaseChange.isOpenImmersion_map_of_baseChange`, the open subscheme
`Proj ℬ` of `Proj 𝒜` is the preimage of the open subscheme `Spec S` of `Spec R` under the
structure morphism `Proj 𝒜 ⟶ Spec R`. The instance `IsOpenImmersion (Proj.map f hf)` is not a
real hypothesis — it is `CodexAIGC.Stacks.ProjBaseChange.isOpenImmersion_map_of_baseChange` — but it is
needed to form `Scheme.Hom.opensRange` in the statement. -/
theorem opensRange_map_of_baseChange [IsOpenImmersion (Proj.map f hf)] :
    (Proj.map f hf).opensRange =
      (Proj.toSpecZero 𝒜 ≫ Spec.map (ofHom (algebraMap R ↥(𝒜 0)))) ⁻¹ᵁ
        (Spec.map (ofHom (algebraMap R S))).opensRange :=
  Proj.opensRange_eq_preimage_of_isPullback
    (isPullback_map_of_baseChange 𝒜 S hf he he' hee' he'e hfe).flip

end Transport

end CodexAIGC.Stacks.ProjBaseChange

end

#print axioms CodexAIGC.Stacks.ProjBaseChange.isPullback_Spec_awayMap_toZero
#print axioms CodexAIGC.Stacks.ProjBaseChange.isPullback_map_toSpecZero
#print axioms CodexAIGC.Stacks.ProjBaseChange.isPullback_map_Spec
#print axioms CodexAIGC.Stacks.ProjBaseChange.isPullback_map_of_baseChange
#print axioms CodexAIGC.Stacks.ProjBaseChange.opensRange_map_of_baseChange
