import CodexAIGCStacksAffineBlowupClassifying
import CodexAIGCStacksBlowupOffCenter
import CodexAIGCStacksRegularIdealComplement

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Morphisms/Closure/SchemeTheoreticallyDense.lean
SHA-256 d4ce60df0c703836bad2974b3ee4528c019bc7eb2b72c803bf7276f108aa3827
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/UniversalProperty.lean
SHA-256 b5bf06938229e20cc0a01f7444def778513bbdfafcd9908ea10a0da160aa8552
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/Existence.lean
SHA-256 ee7625d1da9f1120d65c6a784c4bceb61ad22d83803918d4b4c526234a3c2f19
-/

/-!
# Uniqueness and gluing of the classifying morphism

The equalizer argument of Stacks tag 01RH uses scheme-theoretic dominance.
It gives uniqueness over the complement of the centre, and glues the
classifying morphisms of the affine construction.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace CodexAIGC.Stacks.Blowup

variable {S T : Scheme.{u}}

theorem eq_of_isSchemeTheoreticallyDominant_ι {S : Scheme.{u}} {X Y : Over S}
    (f g : X ⟶ Y) (U : X.left.Opens) [IsSchemeTheoreticallyDominant U.ι]
    [IsSeparated Y.hom] (hfg : U.ι ≫ f.left = U.ι ≫ g.left) :
    f = g := by
  let e : equalizer f g ⟶ X := equalizer.ι f g
  let a : Over.mk (U.ι ≫ X.hom) ⟶ equalizer f g := equalizer.lift
      (Over.homMk U.ι : Over.mk (U.ι ≫ X.hom) ⟶ X) (by ext; exact hfg)
  have hae : a.left ≫ e.left = U.ι := by
    rw [← Over.comp_left, equalizer.lift_ι]; rfl
  have hker : e.left.ker = ⊥ := by
    apply le_bot_iff.mp
    calc
      e.left.ker ≤ (a.left ≫ e.left).ker := Scheme.Hom.le_ker_comp _ _
      _ = U.ι.ker := by rw [hae]
      _ = ⊥ := U.ι.ker_eq_bot
  have : IsIso e.left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  have : IsIso ((Over.forget S).map e) := by change IsIso e.left; infer_instance
  have : IsIso e := isIso_of_reflects_iso e (Over.forget S)
  rw [← cancel_epi (equalizer.ι f g)]
  exact equalizer.condition f g

/-- **Stacks Project, Tag 01RH** for bare scheme morphisms. Two morphisms `T ⟶ S'` with the
same composite to `S` along a separated `b : S' ⟶ S` are equal as soon as they agree on a
scheme-theoretically dense open subscheme of `T`. -/
theorem eq_of_eq_restrict {S' T : Scheme.{u}} (b : S' ⟶ S) [IsSeparated b] {f : T ⟶ S}
    (g₁ g₂ : T ⟶ S') (h₁ : g₁ ≫ b = f) (h₂ : g₂ ≫ b = f)
    (U : T.Opens) (hU : IsSchemeTheoreticallyDominant U.ι)
    (h : U.ι ≫ g₁ = U.ι ≫ g₂) : g₁ = g₂ := by
  have : IsSeparated (Over.mk b).hom := ‹IsSeparated b›
  letI := hU
  exact congrArg CommaMorphism.left (eq_of_isSchemeTheoreticallyDominant_ι
    (X := Over.mk f) (Y := Over.mk b) (Over.homMk g₁ h₁) (Over.homMk g₂ h₂) U h)

/-- A morphism `b` restricting to an isomorphism over an open `V` of its target cancels on the
left of morphisms whose composite with `b` factors through `V`. -/
theorem eq_of_isIso_morphismRestrict {S' W : Scheme.{u}} {b : S' ⟶ S} {V : S.Opens}
    [IsIso (b ∣_ V)] (h₁ h₂ : W ⟶ S') (hb : h₁ ≫ b = h₂ ≫ b)
    (hr : Set.range (h₁ ≫ b).base ⊆ (V : Set S)) : h₁ = h₂ := by
  have key : ∀ g : W ⟶ S', Set.range (g ≫ b).base ⊆ (V : Set S) →
      ∃ l : W ⟶ (b ⁻¹ᵁ V).toScheme, l ≫ (b ⁻¹ᵁ V).ι = g := fun g hg =>
    ⟨IsOpenImmersion.lift _ g (by
      rw [Scheme.Opens.range_ι]
      rintro x ⟨w, rfl⟩
      exact hg ⟨w, rfl⟩), IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨l₁, e₁⟩ := key h₁ hr
  obtain ⟨l₂, e₂⟩ := key h₂ (by rwa [← hb])
  have step : l₁ ≫ (b ∣_ V) = l₂ ≫ (b ∣_ V) := by
    apply (cancel_mono V.ι).1
    rw [Category.assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc, ← Category.assoc,
      e₁, e₂, hb]
  rw [← e₁, ← e₂, (cancel_mono (b ∣_ V)).1 step]

/-- The inverse image of an open `V` maps into `V`. -/
theorem range_preimage_ι_comp {T : Scheme.{u}} (f : T ⟶ S) (V : S.Opens) :
    Set.range ((f ⁻¹ᵁ V).ι ≫ f).base ⊆ (V : Set S) := by
  rintro x ⟨w, rfl⟩
  exact w.2

/-- The inverse image of the complement of the closed subscheme cut out by `I` is the
complement of the closed subscheme cut out by the inverse image of `I`. -/
theorem preimage_compl_support {T : Scheme.{u}} (I : S.IdealSheafData) (f : T ⟶ S) :
    f ⁻¹ᵁ I.support.compl = (I.comap f).support.compl := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

/-- The uniqueness assertion of **Stacks Project, Tag 0806**: a morphism to `S'` over `S` is
determined by its composite with `b`, provided `b` is separated, `b` restricts to an
isomorphism over an open `V` of `S`, and the inverse image of `V` in the source is
scheme-theoretically dense.

For the blowup of `S` in `I` the hypotheses hold with `V` the complement of the center: `b` is
separated by tag 01O2, it is an isomorphism over `V` by tag 02OS part 1, and the inverse image
of `V` is the complement of an effective Cartier divisor, hence scheme-theoretically dense by
tag 07ZU. -/
theorem eq_of_comp_eq {S' T : Scheme.{u}} (b : S' ⟶ S) [IsSeparated b] {V : S.Opens}
    [IsIso (b ∣_ V)] {f : T ⟶ S}
    (hdense : IsSchemeTheoreticallyDominant ((f ⁻¹ᵁ V).ι))
    (g₁ g₂ : T ⟶ S') (h₁ : g₁ ≫ b = f) (h₂ : g₂ ≫ b = f) : g₁ = g₂ := by
  refine eq_of_eq_restrict b _ _ h₁ h₂ _ hdense ?_
  refine eq_of_isIso_morphismRestrict (b := b) (V := V) _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, h₁, h₂]
  · rw [Category.assoc, h₁]
    exact range_preimage_ι_comp f V

/-- **Existence of a morphism over `S` is local on the source.** Let `b : S' ⟶ S` be separated
and an isomorphism over an open `V` of `S`, and let `f : T ⟶ S`. If the inverse image of `V` is
scheme-theoretically dense in every scheme mapping to `T` by an open immersion, then a family of
morphisms over `S` defined on an open cover of `T` glues: they agree on the overlaps by the
uniqueness half of Stacks tag 0806.

For the blowup this is what reduces the existence half of tag 0806 to a statement local on the
source: `V` is the complement of the centre, the density hypothesis is tag 07ZU applied to the
effective Cartier divisors cut out on the members of the cover, and separatedness is tag 01O2. -/
theorem exists_hom_of_isOpenCover (b : S' ⟶ S) [IsSeparated b] {V : S.Opens} [IsIso (b ∣_ V)]
    (f : T ⟶ S)
    (hdense : ∀ (W : Scheme.{u}) (p : W ⟶ T), IsOpenImmersion p →
      IsSchemeTheoreticallyDominant (((p ≫ f) ⁻¹ᵁ V).ι))
    {s : Type*} (U : s → T.Opens) (hU : TopologicalSpace.IsOpenCover U)
    (hex : ∀ i, ∃ g : (U i).toScheme ⟶ S', g ≫ b = (U i).ι ≫ f) :
    ∃ g : T ⟶ S', g ≫ b = f := by
  choose g hg using hex
  have hcomp : ∀ i j : s, pullback.fst (U i).ι (U j).ι ≫ g i =
      pullback.snd (U i).ι (U j).ι ≫ g j := by
    intro i j
    refine eq_of_comp_eq b (f := (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫ f)
      (hdense _ _ inferInstance) _ _ ?_ ?_
    · simp only [Category.assoc]
      rw [hg i]
    · simp only [Category.assoc]
      rw [hg j, pullback.condition_assoc]
  refine ⟨(T.openCoverOfIsOpenCover U hU).glueMorphisms g hcomp, ?_⟩
  refine Scheme.Cover.hom_ext (T.openCoverOfIsOpenCover U hU) _ _ fun i => ?_
  exact (congrArg (· ≫ b)
    (Scheme.Cover.ι_glueMorphisms (T.openCoverOfIsOpenCover U hU) g hcomp i)).trans (hg i)

/-- **The existence half of Stacks tag 0806 over an affine base, from local data.**

Let `X` be a scheme over `Spec R` and `I ⊆ R` an ideal. Then `X` admits a morphism to the blowup
of `Spec R` in `I` over `Spec R` as soon as

* the blowup is an isomorphism over an open `V` of `Spec R` (tag 02OS part 1);
* the inverse image of `V` is scheme-theoretically dense in every open of `X` (tag 07ZU, applied
  to the effective Cartier divisor cut out on each open);
* on each member of some open cover of `X`, the inverse image of `I` is generated by a single
  nonzerodivisor.

Separatedness of the blowup of an affine scheme, the remaining input of
`CodexAIGC.Stacks.Blowup.exists_hom_of_isOpenCover`, is `CodexAIGC.Stacks.Blowup.instIsSeparatedToSpec`. -/
theorem exists_hom_toSpec_of_isOpenCover {R : Type u} [CommRing R] (I : Ideal R)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {V : (Spec (CommRingCat.of R)).Opens} [IsIso (toSpec I ∣_ V)]
    (hdense : ∀ (W : Scheme.{u}) (p : W ⟶ X), IsOpenImmersion p →
      IsSchemeTheoreticallyDominant (((p ≫ f) ⁻¹ᵁ V).ι))
    {s : Type*} (U : s → X.Opens) (hU : TopologicalSpace.IsOpenCover U)
    (hprincipal : ∀ i, ∃ t : Γ((U i).toScheme, ⊤),
      I.map (specHomRingHom ((U i).ι ≫ f)) = Ideal.span {t} ∧
        t ∈ nonZeroDivisors Γ((U i).toScheme, ⊤)) :
    ∃ g : X ⟶ blowUpSpec I, g ≫ toSpec I = f := by
  refine exists_hom_of_isOpenCover (toSpec I) f hdense U hU fun i => ?_
  obtain ⟨t, hIt, htz⟩ := hprincipal i
  exact exists_hom_toSpec I ((U i).ι ≫ f) t hIt htz


/-- The original regular-generator hypothesis gives scheme-theoretic dominance
of the centre complement and of all its pullbacks along open immersions. -/
theorem centreComplement_dominant_of_locallyRegular (I : S.IdealSheafData) (f : T ⟶ S)
    (hreg : ∀ x : T, ∃ W : T.affineOpens, x ∈ W.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(T, W.1), (I.comap f).ideal W = Ideal.span {t}) :
    IsSchemeTheoreticallyDominant ((f ⁻¹ᵁ I.support.compl).ι) ∧
      (∀ (W : Scheme.{u}) (p : W ⟶ T), IsOpenImmersion p →
        IsSchemeTheoreticallyDominant (((p ≫ f) ⁻¹ᵁ I.support.compl).ι)) := by
  let V : T.Opens := (I.comap f).support.compl
  have hV : f ⁻¹ᵁ I.support.compl = V := preimage_compl_support I f
  letI : IsAffineHom V.ι := isAffineHom_compl_support_of_principal (I.comap f) (fun x => by
    obtain ⟨W, hW, t, _, ht⟩ := hreg x
    exact ⟨W, hW, t, ht⟩)
  have hTop := isSchemeTheoreticallyDominant_compl_support_restrict (I.comap f) hreg ⊤
  letI : IsIso ((⊤ : T.Opens).ι) := inferInstanceAs (IsIso (Scheme.topIso T).hom)
  letI : IsSchemeTheoreticallyDominant V.ι := by
    refine ⟨?_⟩
    rw [← Scheme.Hom.ker_comp_of_isIso ((⊤ : T.Opens).ι.preimageIso V).hom V.ι,
      Scheme.Hom.preimageIso_hom_ι, Scheme.Hom.ker_comp, hTop.ker_eq_bot,
      Scheme.IdealSheafData.map_bot]
    exact (⊤ : T.Opens).ι.ker_eq_bot
  constructor
  · rw [hV]
    infer_instance
  · intro W p hp
    letI := hp
    rw [Scheme.Hom.comp_preimage, hV]
    exact IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict p V)

/-- Two morphisms to the same relative Rees blowup over the base coincide
when the inverse image of the centre is locally generated by a nonzerodivisor. -/
theorem hom_blowUp_unique_of_locallyRegular (I : S.IdealSheafData) (f : T ⟶ S)
    (hreg : ∀ x : T, ∃ W : T.affineOpens, x ∈ W.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(T, W.1), (I.comap f).ideal W = Ideal.span {t})
    (g₁ g₂ : T ⟶ blowUp I)
    (h₁ : g₁ ≫ blowUpToBase I = f) (h₂ : g₂ ≫ blowUpToBase I = f) : g₁ = g₂ := by
  letI : IsIso (blowUpToBase I ∣_ I.support.compl) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support I I.support.compl (fun _ hx => hx)
  apply eq_of_comp_eq (blowUpToBase I) (V := I.support.compl) (f := f) _ g₁ g₂ h₁ h₂
  exact (centreComplement_dominant_of_locallyRegular I f hreg).1

/-- Local lifts into the actual relative Rees blowup glue when the inverse
image of the centre is locally generated by a nonzerodivisor. -/
theorem existsUnique_hom_blowUp_of_isOpenCover (I : S.IdealSheafData) (f : T ⟶ S)
    (hreg : ∀ x : T, ∃ W : T.affineOpens, x ∈ W.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(T, W.1), (I.comap f).ideal W = Ideal.span {t})
    {s : Type*} (U : s → T.Opens) (hU : TopologicalSpace.IsOpenCover U)
    (hex : ∀ i, ∃ g : (U i).toScheme ⟶ blowUp I, g ≫ blowUpToBase I = (U i).ι ≫ f) :
    ∃! g : T ⟶ blowUp I, g ≫ blowUpToBase I = f := by
  letI : IsIso (blowUpToBase I ∣_ I.support.compl) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support I I.support.compl (fun _ hx => hx)
  obtain ⟨g, hg⟩ := exists_hom_of_isOpenCover (blowUpToBase I) (V := I.support.compl)
    f (centreComplement_dominant_of_locallyRegular I f hreg).2 U hU hex
  exact ⟨g, hg, fun h hh => hom_blowUp_unique_of_locallyRegular I f hreg h g hh hg⟩

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.eq_of_isSchemeTheoreticallyDominant_ι
#print axioms CodexAIGC.Stacks.Blowup.eq_of_comp_eq
#print axioms CodexAIGC.Stacks.Blowup.exists_hom_toSpec_of_isOpenCover
#print axioms CodexAIGC.Stacks.Blowup.centreComplement_dominant_of_locallyRegular
#print axioms CodexAIGC.Stacks.Blowup.hom_blowUp_unique_of_locallyRegular
#print axioms CodexAIGC.Stacks.Blowup.existsUnique_hom_blowUp_of_isOpenCover
