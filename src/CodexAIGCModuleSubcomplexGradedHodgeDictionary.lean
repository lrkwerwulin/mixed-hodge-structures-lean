import CodexAIGCModuleSubcomplexProjectedHodgeRanges
import CodexAIGCExactFunctorGradedHodgeImage
import CodexAIGCBifilteredWeightGradedComplex

/-! Prepared, unverified: the canonical categorical cokernel/actual range
weighted-grade isomorphism preserves the genuine induced Hodge image. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
open CategoryTheory CategoryTheory.Limits HomologicalComplex ExactFunctorFiltrations
variable {K : Type} [Field K] {C : CochainComplex (ModuleCat.{0} K) ℤ}
  (W : ℤ → Subobject C) (hW : Monotone W)
  (hbound : ∀ i : ℤ, ∃ a b : ℤ,
    IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧ IsIso ((W b).arrow.f i))

lemma categoricalRangeWeightGradedIso_hodgeImage (H : Subobject C) (a i : ℤ) :
    (termRange (subquotientHodgeStep (W (a-1)) (W a) H (hW (by omega))) i).map
      ((categoricalRangeWeightGradedIso W hW hbound a).hom.f i).hom =
    ((termRange H i).comap (termRange (W a) i).subtype).map
      (gradedClass (termRange (W a) i) (termRange (W (a-1)) i)) := by
  let g := Subobject.ofLE (W a ⊓ H) (W a) inf_le_left ≫
    cokernel.π (Subobject.ofLE (W (a-1)) (W a) (hW (by omega)))
  change (termRange (imageSubobject g) i).map _ = _
  rw [termRange_image, ← LinearMap.range_comp]
  have hc : ((categoricalRangeWeightGradedIso W hW hbound a).hom.f i).hom.comp
      (g.f i).hom =
    (termSubquotientProjection (W (a-1)) (W a) (hW (by omega)) i).comp
      ((Subobject.ofLE (W a ⊓ H) (W a) inf_le_left).f i).hom := by
    apply LinearMap.ext
    intro x
    have hp := congrArg (fun t : (W a : CochainComplex (ModuleCat K) ℤ) ⟶
      (weighted W hW hbound).weightGraded a =>
      (t.f i).hom (((Subobject.ofLE (W a ⊓ H) (W a) inf_le_left).f i).hom x))
      (categoricalRangeWeightGradedIso_projection W hW hbound a)
    exact hp
  rw [hc]
  exact termProjectedIntersection_range (W (a-1)) (W a) H (hW (by omega)) i

lemma categoricalRangeWeightGradedIso_hodge
    (F : ℤ → Subobject C) (hF : Antitone F)
    (hFbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsIso ((F a).arrow.f i) ∧ IsZero ((F b : CochainComplex (ModuleCat K) ℤ).X i))
    (a p i : ℤ) :
    (termRange (subquotientHodgeStep (W (a-1)) (W a) (F p) (hW (by omega))) i).map
      ((categoricalRangeWeightGradedIso W hW hbound a).hom.f i).hom =
    (((bifiltered W F hW hF hbound hFbound).weightGradedFiltered a).filtration i).step p :=
  categoricalRangeWeightGradedIso_hodgeImage W hW hbound (F p) a i

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations