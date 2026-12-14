import CodexAIGCModuleSubcomplexTermQuotientDictionary

/-! Prepared, unverified: the project's actual range-weight graded complex
is the genuine categorical cokernel of the actual subcomplex inclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {K : Type} [Field K] {C : CochainComplex (ModuleCat.{0} K) ℤ}
  (W : ℤ → Subobject C) (hW : Monotone W)
  (hbound : ∀ i : ℤ, ∃ a b : ℤ,
    IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧ IsIso ((W b).arrow.f i))

def rangeWeightGradedProjection (a : ℤ) :
    (W a : CochainComplex (ModuleCat K) ℤ) ⟶ (weighted W hW hbound).weightGraded a where
  f i := ModuleCat.ofHom (termSubquotientProjection (W (a-1)) (W a) (hW (by omega)) i)
  comm' i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change gradedClass (termRange (W a) j) (termRange (W (a-1)) j)
      ⟨(C.d i j).hom (((W a).arrow.f i).hom x), _⟩ =
      gradedClass (termRange (W a) j) (termRange (W (a-1)) j)
        ⟨((W a).arrow.f j).hom (((W a : CochainComplex (ModuleCat K) ℤ).d i j).hom x), _⟩
    congr 1
    apply Subtype.ext
    exact congrArg (fun t : (W a : CochainComplex (ModuleCat K) ℤ).X i ⟶ C.X j =>
      t.hom x) ((W a).arrow.comm i j)

lemma rangeWeightGradedProjection_zero (a : ℤ) :
    Subobject.ofLE (W (a-1)) (W a) (hW (by omega)) ≫
      rangeWeightGradedProjection W hW hbound a = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (termSubquotientProjection_exact (W (a-1)) (W a) (hW (by omega)) i).apply_apply_eq_zero x

def rangeWeightGradedProjectionIsCokernel (a : ℤ) :
    IsColimit (CokernelCofork.ofπ (rangeWeightGradedProjection W hW hbound a)
      (rangeWeightGradedProjection_zero W hW hbound a)) := by
  apply HomologicalComplex.isColimitOfEval
  intro i
  exact (isColimitMapCoconeCoforkEquiv'
    (HomologicalComplex.eval (ModuleCat K) (.up ℤ) i)
    (rangeWeightGradedProjection_zero W hW hbound a)).symm
    (termSubquotientProjectionIsCokernel (W (a-1)) (W a) (hW (by omega)) i)

def categoricalRangeWeightGradedIso (a : ℤ) :
    cokernel (Subobject.ofLE (W (a-1)) (W a) (hW (by omega))) ≅
      (weighted W hW hbound).weightGraded a :=
  (cokernelIsCokernel (Subobject.ofLE (W (a-1)) (W a) (hW (by omega)))).coconePointUniqueUpToIso
    (rangeWeightGradedProjectionIsCokernel W hW hbound a)

@[reassoc]
lemma categoricalRangeWeightGradedIso_projection (a : ℤ) :
    cokernel.π (Subobject.ofLE (W (a-1)) (W a) (hW (by omega))) ≫
      (categoricalRangeWeightGradedIso W hW hbound a).hom =
    rangeWeightGradedProjection W hW hbound a :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (Subobject.ofLE (W (a-1)) (W a) (hW (by omega))))
    (rangeWeightGradedProjectionIsCokernel W hW hbound a) WalkingParallelPair.one

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations