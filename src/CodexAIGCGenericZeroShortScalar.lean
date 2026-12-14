import CodexAIGCGenericZeroShortHomology
import CodexAIGCShortComplexScalarFiltration

/-! Prepared and unverified: canonical scalar homology of a zero-arrow
short complex agrees with scalar extension of its genuine middle module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ModuleShortHomologyClasses
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] [Algebra K S]
  (hf : (algebraMap K S).Flat) (T : ShortComplex (ModuleCat K))

theorem scalar_zero_arrow {M N : ModuleCat K} (d : M ⟶ N) (hd : d.hom = 0) :
    ((ModuleCat.extendScalars (algebraMap K S)).map d).hom = 0 := by
  have hz : d = 0 := ModuleCat.hom_ext hd
  rw [hz,Functor.map_zero]
  rfl

theorem zeroShort_scalar_square (hfT : T.f.hom = 0) (hgT : T.g.hom = 0) :
    letI := extendScalars_preservesHomology (algebraMap K S) hf
    let U := T.map (ModuleCat.extendScalars (algebraMap K S))
    let hfU : U.f.hom = 0 := scalar_zero_arrow (S:=S) T.f hfT
    let hgU : U.g.hom = 0 := scalar_zero_arrow (S:=S) T.g hgT
    (zeroShortHomologyEquiv U hfU hgU).toLinearMap.comp
      (ShortComplexScalarCycles.tensorQuotientHomologyEquiv hf T).toLinearMap =
    (NativeScalarExtension.tensorEquiv (S:=S) T.X₂).symm.toLinearMap.comp
      ((zeroShortQuotientEquiv T hfT hgT).baseChange K S).toLinearMap := by
  letI := extendScalars_preservesHomology (algebraMap K S) hf
  let U := T.map (ModuleCat.extendScalars (algebraMap K S))
  have hfU : U.f.hom = 0 := scalar_zero_arrow (S:=S) T.f hfT
  have hgU : U.g.hom = 0 := scalar_zero_arrow (S:=S) T.g hgT
  let u := NativeScalarExtension.tensorEquiv (S:=S) T.X₂
  have hs : Function.Surjective (T.moduleCatLeftHomologyData.π.hom.baseChange S) :=
    LinearMap.baseChange_surjective S (LinearMap.range T.moduleCatToCycles).mkQ_surjective
  have hp := congrArg (fun f => f.baseChange S)
    (GenericZeroPage.cohomologyEquiv_projection T.g.hom T.moduleCatToCycles hgT
      (toCycles_eq_zero_of_f_eq_zero T hfT))
  rw [LinearMap.baseChange_comp] at hp
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hs y
  have hq := ShortComplexScalarCycles.tensorQuotientHomologyEquiv_projection hf T x
  change zeroShortHomologyEquiv U hfU hgU
    (ShortComplexScalarCycles.tensorQuotientHomologyEquiv hf T
      (T.moduleCatLeftHomologyData.π.hom.baseChange S x)) = _
  rw [hq]
  change zeroShortHomologyEquiv U hfU hgU
    ((U.moduleCatLeftHomologyData.π ≫ U.moduleCatHomologyIso.inv).hom
      (ShortComplexScalarCycles.tensorCyclesEquiv hf T x)) =
    u.symm (((zeroShortQuotientEquiv T hfT hgT).baseChange K S)
      (T.moduleCatLeftHomologyData.π.hom.baseChange S x))
  rw [zeroShortHomologyEquiv_projection]
  apply u.injective
  rw [LinearEquiv.apply_symm_apply]
  have hi := ShortComplexScalarCycles.tensorCyclesEquiv_embedding hf T x
  have hz := LinearMap.congr_fun hp x
  exact hi.trans hz.symm

end CodexAIGC.MixedHodge.ModuleShortHomologyClasses
