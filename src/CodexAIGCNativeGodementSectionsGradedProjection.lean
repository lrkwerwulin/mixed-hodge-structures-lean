import CodexAIGCNativeGodementSectionsNativeWeightGradedIso

/-! Prepared and unverified. Canonical quotient projections, including the
selected-subobject equality dictionary, retain their actual arrows. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
variable {A : Type*} [Category* A] [Abelian A] {C : A}

@[reassoc]
lemma subobjectQuotientIsoOfEq_projection
    (P Q P' Q' : Subobject C) (hp : P = P') (hq : Q = Q')
    (h : P ≤ Q) (h' : P' ≤ Q') :
    cokernel.π (Subobject.ofLE P Q h) ≫
      (subobjectQuotientIsoOfEq P Q P' Q' hp hq h h').hom =
    (eqToIso (congrArg (fun S : Subobject C => (S : A)) hq)).hom ≫
      cokernel.π (Subobject.ofLE P' Q' h') := by
  subst P'
  subst Q'
  simp [subobjectQuotientIsoOfEq]

variable {K : Type} [Field K] {D : CochainComplex (ModuleCat.{0} K) ℤ}
    (W : ℤ → Subobject D) (hW : Monotone W)
    (hb : ∀ i : ℤ, ∃ a b : ℤ,
      IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧ IsIso ((W b).arrow.f i))

@[reassoc]
lemma rangeWeightGradedProjection_iso_inv (a : ℤ) :
    rangeWeightGradedProjection W hW hb a ≫
      (categoricalRangeWeightGradedIso W hW hb a).inv =
    cokernel.π (Subobject.ofLE (W (a-1)) (W a) (hW (by omega))) := by
  rw [← categoricalRangeWeightGradedIso_projection W hW hb a]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations