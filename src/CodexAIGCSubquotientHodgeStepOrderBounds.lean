import CodexAIGCExactFunctorGradedHodgeImage

/-! Prepared, unverified: actual subquotient Hodge images are monotone in
H and have the true extreme values. These are generic categorical facts,
not purity or a chosen filtration comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {A : Type*} [Category* A] [Abelian A] {C : A}

lemma subquotientHodgeStep_mono (P Q H H' : Subobject C) (h : P ≤ Q) (hh : H ≤ H') :
    subquotientHodgeStep P Q H h ≤ subquotientHodgeStep P Q H' h := by
  let t := Subobject.ofLE (Q ⊓ H) (Q ⊓ H') (inf_le_inf le_rfl hh)
  have ht : t ≫ (Subobject.ofLE (Q ⊓ H') Q inf_le_left ≫
      cokernel.π (Subobject.ofLE P Q h)) =
      Subobject.ofLE (Q ⊓ H) Q inf_le_left ≫ cokernel.π (Subobject.ofLE P Q h) := by
    dsimp only [t]
    rw [← Category.assoc, Subobject.ofLE_comp_ofLE]
  unfold subquotientHodgeStep
  simpa only [ht] using imageSubobject_comp_le t
    (Subobject.ofLE (Q ⊓ H') Q inf_le_left ≫ cokernel.π (Subobject.ofLE P Q h))

lemma subquotientHodgeStep_top (P Q : Subobject C) (h : P ≤ Q) :
    subquotientHodgeStep P Q ⊤ h = ⊤ := by
  unfold subquotientHodgeStep
  let e : ((Q ⊓ ⊤ : Subobject C) : A) ≅ (Q : A) := {
    hom := Subobject.ofLE _ _ inf_le_left
    inv := Subobject.ofLE _ _ (by simp)
    hom_inv_id := by simp [Subobject.ofLE_comp_ofLE]
    inv_hom_id := by simp [Subobject.ofLE_comp_ofLE] }
  letI := e.isIso_hom
  rw [← Subobject.mk_arrow (imageSubobject (e.hom ≫ cokernel.π (Subobject.ofLE P Q h)))]
  let q := e.hom ≫ cokernel.π (Subobject.ofLE P Q h)
  letI : Epi (imageSubobject q).arrow := epi_of_epi_fac (imageSubobject_arrow_comp q)
  letI : IsIso (imageSubobject q).arrow := isIso_of_mono_of_epi _
  exact Subobject.mk_eq_top_of_isIso _

lemma subquotientHodgeStep_bot (P Q : Subobject C) (h : P ≤ Q) :
    subquotientHodgeStep P Q ⊥ h = ⊥ := by
  unfold subquotientHodgeStep
  have hz0 : IsZero ((⊥ : Subobject C) : A) :=
    IsZero.of_iso (isZero_zero A) Subobject.botCoeIsoZero
  have hz : IsZero ((Q ⊓ ⊥ : Subobject C) : A) :=
    IsZero.of_iso hz0 (Subobject.underlying.mapIso (eqToIso (inf_bot_eq Q : Q ⊓ ⊥ = ⊥)))
  simp only [hz.eq_of_src
    (Subobject.ofLE (Q ⊓ ⊥) Q inf_le_left ≫
      cokernel.π (Subobject.ofLE P Q h)) 0, imageSubobject_zero]

end CodexAIGC.MixedHodge.ExactFunctorFiltrations