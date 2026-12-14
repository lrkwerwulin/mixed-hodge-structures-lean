import CodexAIGCGenericZeroShortScalar

/-! Prepared and unverified: genuine scalar augmentation between two
zero-arrow short complexes agrees on homology with its actual middle map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.ModuleShortHomologyClasses
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] [Algebra K S]
  (hf : (algebraMap K S).Flat) (T : ShortComplex (ModuleCat K))
  (U : ShortComplex (ModuleCat S))
  (φ : T.map (ModuleCat.extendScalars (algebraMap K S)) ⟶ U)

theorem zeroAugmentedShort_square
    (hfT : T.f.hom = 0) (hgT : T.g.hom = 0)
    (hfU : U.f.hom = 0) (hgU : U.g.hom = 0) :
    letI := extendScalars_preservesHomology (algebraMap K S) hf
    ((zeroShortHomologyEquiv U hfU hgU).toLinearMap.comp
      (ShortComplex.homologyMap φ).hom).comp
        (ShortComplexScalarCycles.tensorQuotientHomologyEquiv hf T).toLinearMap =
    (φ.τ₂.hom.comp (NativeScalarExtension.tensorEquiv (S:=S) T.X₂).symm.toLinearMap).comp
      ((zeroShortQuotientEquiv T hfT hgT).baseChange K S).toLinearMap := by
  letI := extendScalars_preservesHomology (algebraMap K S) hf
  have hN := zeroShortHomologyEquiv_natural φ
    (scalar_zero_arrow (S:=S) T.f hfT) (scalar_zero_arrow (S:=S) T.g hgT) hfU hgU
  have hS := zeroShort_scalar_square hf T hfT hgT
  have h := congrArg (fun q => q.comp
    (ShortComplexScalarCycles.tensorQuotientHomologyEquiv hf T).toLinearMap) hN
  simp only [LinearMap.comp_assoc] at h ⊢
  exact h.trans (congrArg (fun q => φ.τ₂.hom.comp q) hS)

end CodexAIGC.MixedHodge.ModuleShortHomologyClasses
