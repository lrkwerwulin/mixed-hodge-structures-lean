import CodexAIGCStacksIteratedBlowupBaseChange

/-! Stacks 080I, part (2), on the same relative Rees models.
The schematic image comparison is computed by restriction of kernel ideals. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace CodexAIGC.Stacks.Blowup

section KernelRestriction

variable {X Y X' Y' : Scheme.{u}}

/-- The ideal of the scheme-theoretic image commutes with open base change. -/
private theorem ker_of_open_baseChange (f : X ⟶ Y) [QuasiCompact f]
    (f' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y) [IsOpenImmersion b]
    (h : IsPullback f' a b f) : f'.ker = f.ker.comap b := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f f' a b h U

end KernelRestriction

section SourceChange

variable {A B C Z : Scheme.{u}} (i : Z ⟶ A) (p : A ⟶ B) (c : C ⟶ B)

/-- The map on pullbacks induced by changing the source. -/
def baseChangeSourceMap : pullback (i ≫ p) c ⟶ pullback p c :=
  pullback.lift (pullback.fst (i ≫ p) c ≫ i) (pullback.snd (i ≫ p) c)
    (by rw [Category.assoc]; exact pullback.condition)

@[reassoc]
theorem baseChangeSourceMap_fst :
    baseChangeSourceMap i p c ≫ pullback.fst p c = pullback.fst (i ≫ p) c ≫ i :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem baseChangeSourceMap_snd :
    baseChangeSourceMap i p c ≫ pullback.snd p c = pullback.snd (i ≫ p) c :=
  pullback.lift_snd _ _ _

theorem isPullback_baseChangeSourceMap :
    IsPullback (baseChangeSourceMap i p c) (pullback.fst (i ≫ p) c) (pullback.fst p c) i := by
  have h := (IsPullback.of_hasPullback (i ≫ p) c).flip
  rw [← baseChangeSourceMap_snd i p c] at h
  exact h.of_right (baseChangeSourceMap_fst i p c) (IsPullback.of_hasPullback p c).flip

end SourceChange

section Composition

variable {X S : Scheme.{u}}

/-- The complement whose image defines the strict transform has affine inclusion. -/
theorem isAffineHom_strictTransformOpen (f : X ⟶ S) (I : S.IdealSheafData) :
    IsAffineHom (strictTransformOpen f I).ι := by
  let V : (blowUp I).Opens := (exceptionalIdeal I).support.compl
  let p := pullback.snd f (blowUpToBase I)
  letI : IsAffineHom V.ι :=
    isAffineHom_compl_support_of_principal (exceptionalIdeal I) fun x => by
      obtain ⟨W, hx, a, _, ha⟩ := exceptionalIdeal_locally_regular I x
      exact ⟨W, hx, a, ha⟩
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) (isPullback_morphismRestrict p V)
    inferInstance

/-- Stacks 080I(2). The strict transform along two successive blowups is
the strict transform along a combined blowup with the stipulated support.
The isomorphism commutes with the inclusions into the corresponding ambient
base changes. -/
theorem strictTransform_comp_blowUp (f : X ⟶ S) (I K : S.IdealSheafData)
    (J : (blowUp I).IdealSheafData)
    (hK : (K.support : Set S) = (I.support : Set S) ∪
      (blowUpToBase I).base '' (J.support : Set (blowUp I)))
    (e : Over.mk (blowUpToBase J ≫ blowUpToBase I) ≅ Over.mk (blowUpToBase K)) :
    let f₁ := strictTransformToBlowUp f I
    let V₂' := strictTransformOpen f₁ J
    let Vₖ := strictTransformOpen f K
    ∃ α : V₂'.ι.image ≅ Vₖ.ι.image,
      α.hom ≫ Vₖ.ι.imageι =
        V₂'.ι.imageι ≫
          baseChangeSourceMap (strictTransformOpen f I).ι.imageι
            (pullback.snd f (blowUpToBase I)) (blowUpToBase J) ≫
          (iteratedBaseChangeIso f (blowUpToBase I) (blowUpToBase J) (blowUpToBase K) e).hom := by
  let b := blowUpToBase I
  let c := blowUpToBase J
  let d := blowUpToBase K
  let V₁ := strictTransformOpen f I
  let i := V₁.ι.imageι
  let p := pullback.snd f b
  let s := pullback.fst p c
  let j := baseChangeSourceMap i p c
  let V₂ := strictTransformOpen p J
  let V₂' := strictTransformOpen (strictTransformToBlowUp f I) J
  let Vₖ := strictTransformOpen f K
  let g := (iteratedBaseChangeIso f b c d e).hom
  let W := g ⁻¹ᵁ Vₖ
  let a := V₂.ι ≫ s
  let t := (a ⁻¹ᵁ V₁).ι
  have hcart := isPullback_baseChangeSourceMap i p c
  letI : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hcart.flip inferInstance
  letI : IsOpenImmersion a := isOpenImmersion_strictTransformOpen_ι_fst p J
  letI : IsAffineHom V₁.ι := isAffineHom_strictTransformOpen f I
  have hkerRestrict : (j ∣_ V₂).ker = t.ker := by
    have h := (isPullback_morphismRestrict j V₂).paste_vert hcart
    rw [ker_of_open_baseChange i (j ∣_ V₂) _ a h]
    rw [show i.ker = V₁.ι.ker from V₁.ι.ker.ker_subschemeι]
    exact (ker_of_open_baseChange V₁.ι t (a ∣_ V₁) a
      (isPullback_morphismRestrict a V₁).flip).symm
  have hV₂' : V₂' = j ⁻¹ᵁ V₂ := by
    change pullback.snd (i ≫ p) c ⁻¹ᵁ (exceptionalIdeal J).support.compl =
      j ⁻¹ᵁ (pullback.snd p c ⁻¹ᵁ (exceptionalIdeal J).support.compl)
    rw [← Scheme.Hom.comp_preimage, baseChangeSourceMap_snd]
  have hW : W = (s ⁻¹ᵁ V₁) ⊓ V₂ :=
    iteratedBaseChangeIso_preimage_strictTransformOpen f I K J hK e
  have hRange : (t ≫ V₂.ι).opensRange = W := by
    change (((a ⁻¹ᵁ V₁).ι) ≫ V₂.ι).opensRange = W
    rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, hW]
    change V₂.ι ''ᵁ ((V₂.ι ≫ s) ⁻¹ᵁ V₁) = _
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_comm]
  have hComp : (t ≫ V₂.ι).ker = W.ι.ker := by
    calc
      (t ≫ V₂.ι).ker = ((t ≫ V₂.ι).isoOpensRange.hom ≫ (t ≫ V₂.ι).opensRange.ι).ker :=
        congrArg Scheme.Hom.ker (t ≫ V₂.ι).isoOpensRange_hom_ι.symm
      _ = W.ι.ker := by rw [Scheme.Hom.ker_comp_of_isIso, hRange]
  have hOpen : (V₂'.ι ≫ j).ker = W.ι.ker := by
    rw [hV₂', ← morphismRestrict_ι j V₂, Scheme.Hom.ker_comp, hkerRestrict,
      ← Scheme.Hom.ker_comp, hComp]
  let i₂ := V₂'.ι.imageι
  let iₖ := Vₖ.ι.imageι
  let h := i₂ ≫ j ≫ g
  have hj : (i₂ ≫ j).ker = W.ι.ker := by
    rw [← hOpen, Scheme.Hom.ker_comp, Scheme.Hom.ker_comp,
      show i₂.ker = V₂'.ι.ker from V₂'.ι.ker.ker_subschemeι]
  letI : IsIso (g ∣_ Vₖ) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme)
      (f := g) inferInstance Vₖ
  have hk : h.ker = iₖ.ker := by
    have hiₖ : iₖ.ker = Vₖ.ι.ker := Vₖ.ι.ker.ker_subschemeι
    dsimp only [h]
    rw [hiₖ, ← Category.assoc, Scheme.Hom.ker_comp, hj, ← Scheme.Hom.ker_comp,
      ← morphismRestrict_ι g Vₖ, Scheme.Hom.ker_comp_of_isIso]
  letI : IsClosedImmersion h := by dsimp only [h]; infer_instance
  let u := IsClosedImmersion.lift iₖ h hk.ge
  have hu : u ≫ iₖ = h := IsClosedImmersion.lift_fac _ _ _
  letI : IsIso u := IsClosedImmersion.isIso_of_ker_eq h iₖ u hu hk
  exact ⟨asIso u, hu⟩

/-- The strict-transform comparison is compatible with the structure maps
to the successive and combined blowups. -/
theorem strictTransform_comp_blowUp_over_base (f : X ⟶ S) (I K : S.IdealSheafData)
    (J : (blowUp I).IdealSheafData)
    (hK : (K.support : Set S) = (I.support : Set S) ∪
      (blowUpToBase I).base '' (J.support : Set (blowUp I)))
    (e : Over.mk (blowUpToBase J ≫ blowUpToBase I) ≅ Over.mk (blowUpToBase K)) :
    let f₁ := strictTransformToBlowUp f I
    ∃ α : (strictTransformOpen f₁ J).ι.image ≅ (strictTransformOpen f K).ι.image,
      α.hom ≫ strictTransformToBlowUp f K =
        strictTransformToBlowUp f₁ J ≫ e.hom.left := by
  obtain ⟨α, hα⟩ := strictTransform_comp_blowUp f I K J hK e
  refine ⟨α, ?_⟩
  change α.hom ≫ (strictTransformOpen f K).ι.imageι ≫ pullback.snd f (blowUpToBase K) =
    ((strictTransformOpen (strictTransformToBlowUp f I) J).ι.imageι ≫
      pullback.snd (strictTransformToBlowUp f I) (blowUpToBase J)) ≫ e.hom.left
  rw [← Category.assoc, hα]
  simp only [Category.assoc, iteratedBaseChangeIso_hom_snd, baseChangeSourceMap_snd_assoc] <;> rfl

end Composition

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.baseChangeSourceMap
#print axioms CodexAIGC.Stacks.Blowup.isPullback_baseChangeSourceMap
#print axioms CodexAIGC.Stacks.Blowup.isAffineHom_strictTransformOpen
#print axioms CodexAIGC.Stacks.Blowup.strictTransform_comp_blowUp
#print axioms CodexAIGC.Stacks.Blowup.strictTransform_comp_blowUp_over_base
