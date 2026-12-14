import CodexAIGCNativeGodementSectionsGradedProjection

/-! Prepared, unverified: changing selected representatives preserves the
actual intersection/projection image defining a subquotient filtration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
open ExactFunctorFiltrations
variable {A : Type*} [Category* A] [Abelian A] {C : A}

lemma subobjectQuotientIsoOfEq_hodgeImage
    (P Q H P' Q' H' : Subobject C)
    (hp : P = P') (hq : Q = Q') (hh : H = H')
    (h : P ≤ Q) (h' : P' ≤ Q') :
    (Subobject.map (subobjectQuotientIsoOfEq P Q P' Q' hp hq h h').hom).obj
      (subquotientHodgeStep P Q H h) = subquotientHodgeStep P' Q' H' h' := by
  subst P'
  subst Q'
  subst H'
  simpa only [subobjectQuotientIsoOfEq, Iso.refl_hom] using
    Subobject.map_id (subquotientHodgeStep P Q H h)

variable {K : Type} [Field K]
    {D E : CochainComplex (ModuleCat.{0} K) ℤ}

lemma termRange_imageSubobject_map_iso (f : D ⟶ E)
    {E' : CochainComplex (ModuleCat K) ℤ} (e : E ≅ E') (i : ℤ) :
    termRange ((Subobject.map e.hom).obj (imageSubobject f)) i =
      (termRange (imageSubobject f) i).map (e.hom.f i).hom := by
  rw [imageSubobject_map_iso, termRange_image, termRange_image]
  change LinearMap.range ((e.hom.f i).hom.comp (f.f i).hom) = _
  exact LinearMap.range_comp _ _

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations