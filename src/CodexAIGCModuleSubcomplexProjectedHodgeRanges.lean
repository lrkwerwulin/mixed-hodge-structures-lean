import CodexAIGCModuleSubcomplexTermIntersectionImages
import CodexAIGCModuleSubcomplexGradedQuotientDictionary

/-! Prepared, unverified: actual projected categorical intersections have
precisely the induced submodule quotient Hodge range. No range equality
or Hodge compatibility is supplied as a hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {K : Type} [Field K] {C : CochainComplex (ModuleCat.{0} K) ℤ}

lemma termProjectedIntersection_range
    (P Q H : Subobject C) (h : P ≤ Q) (i : ℤ) :
    LinearMap.range ((termSubquotientProjection P Q h i).comp
      ((Subobject.ofLE (Q ⊓ H) Q inf_le_left).f i).hom) =
    ((termRange H i).comap (termRange Q i).subtype).map
      (gradedClass (termRange Q i) (termRange P i)) := by
  have hi := termRange_inf Q H i
  have hc (y : ((Q ⊓ H : Subobject C) : CochainComplex (ModuleCat K) ℤ).X i) :
      (Q.arrow.f i).hom (((Subobject.ofLE (Q ⊓ H) Q inf_le_left).f i).hom y) =
        ((Q ⊓ H).arrow.f i).hom y :=
    congrArg (fun t : ((Q ⊓ H : Subobject C) : CochainComplex (ModuleCat K) ℤ) ⟶ C => (t.f i).hom y)
      (Subobject.ofLE_arrow (inf_le_left : Q ⊓ H ≤ Q))
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨termRangeEquiv Q i
      (((Subobject.ofLE (Q ⊓ H) Q inf_le_left).f i).hom y), ?_, rfl⟩
    change (Q.arrow.f i).hom (((Subobject.ofLE (Q ⊓ H) Q inf_le_left).f i).hom y) ∈ termRange H i
    rw [hc]
    have hm : ((Q ⊓ H).arrow.f i).hom y ∈ termRange (Q ⊓ H) i := ⟨y,rfl⟩
    rw [hi] at hm
    exact hm.2
  · rintro ⟨v,hv,rfl⟩
    have hm : v.val ∈ termRange (Q ⊓ H) i := by
      rw [hi]
      exact ⟨v.property,hv⟩
    obtain ⟨y,hy⟩ := hm
    refine ⟨y, ?_⟩
    change gradedClass (termRange Q i) (termRange P i)
      (termRangeEquiv Q i (((Subobject.ofLE (Q ⊓ H) Q inf_le_left).f i).hom y)) =
      gradedClass (termRange Q i) (termRange P i) v
    apply congrArg (gradedClass (termRange Q i) (termRange P i))
    apply Subtype.ext
    exact (hc y).trans hy

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations