import CodexAIGCContinuousConstantPresheafAugmentation

/-! Genuine zeroth continuous point cochains identify with their coefficient
ring by evaluation on the unique actual free generator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite
open scoped Simplicial
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R]

 def pointZeroSimplex : (TopCat.toSSet.obj (TopCat.of PUnit)).obj (op (SimplexCategory.mk 0)) :=
  (TopCat.toSSetObjEquiv (TopCat.of PUnit) (op (SimplexCategory.mk 0))).symm
    (ContinuousMap.const _ PUnit.unit)

 def pointZeroCochainEvaluation :
    (((continuousCochainFunctor R).obj (op (TopCat.of PUnit))).X 0) →ₗ[R] R where
  toFun φ := (show Module.Dual R (((continuousChainFunctor R).obj (TopCat.of PUnit)).X 0) from φ)
    (((TopCat.toSSet.obj (TopCat.of PUnit)).ιChainComplex
    (R := ModuleCat.of R R) pointZeroSimplex) (1 : R))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pointZeroCochainEvaluation_constant (r : R) :
    pointZeroCochainEvaluation R (continuousConstantZeroCochain R (TopCat.of PUnit) r) = r := by
  have h := ConcreteCategory.congr_hom
    (continuousChainAugmentation_generator R (TopCat.of PUnit) pointZeroSimplex) (1 : R)
  change (r • (continuousChainAugmentation R (TopCat.of PUnit)).hom)
    (((TopCat.toSSet.obj (TopCat.of PUnit)).ιChainComplex
      (R := ModuleCat.of R R) pointZeroSimplex) 1) = r
  rw [LinearMap.smul_apply]
  change (continuousChainAugmentation R (TopCat.of PUnit))
    (((TopCat.toSSet.obj (TopCat.of PUnit)).ιChainComplex
      (R := ModuleCat.of R R) pointZeroSimplex) 1) = 1 at h
  rw [h,smul_eq_mul,mul_one]

lemma pointZeroCochain_constant_evaluation
    (φ : (((continuousCochainFunctor R).obj (op (TopCat.of PUnit))).X 0)) :
    continuousConstantZeroCochain R (TopCat.of PUnit) (pointZeroCochainEvaluation R φ) = φ := by
  change Module.Dual R (((continuousChainFunctor R).obj (TopCat.of PUnit)).X 0) at φ
  have he : ModuleCat.ofHom (continuousConstantZeroCochain R (TopCat.of PUnit)
      (pointZeroCochainEvaluation R φ)) = ModuleCat.ofHom φ := by
    apply SSet.chainComplex_hom_ext
    intro σ
    have hσ : σ = pointZeroSimplex := Subsingleton.elim _ _
    subst σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    have h := ConcreteCategory.congr_hom
      (continuousChainAugmentation_generator R (TopCat.of PUnit) pointZeroSimplex) r
    have hi : ((TopCat.toSSet.obj (TopCat.of PUnit)).ιChainComplex
        (R := ModuleCat.of R R) pointZeroSimplex) r =
      r • ((TopCat.toSSet.obj (TopCat.of PUnit)).ιChainComplex
        (R := ModuleCat.of R R) pointZeroSimplex) 1 := by
      rw [←map_smul,smul_eq_mul,mul_one]
    change (pointZeroCochainEvaluation R φ) •
      (continuousChainAugmentation R (TopCat.of PUnit))
        (((TopCat.toSSet.obj (TopCat.of PUnit)).ιChainComplex
          (R := ModuleCat.of R R) pointZeroSimplex) r) =
      φ (((TopCat.toSSet.obj (TopCat.of PUnit)).ιChainComplex
        (R := ModuleCat.of R R) pointZeroSimplex) r)
    change (continuousChainAugmentation R (TopCat.of PUnit))
      (((TopCat.toSSet.obj (TopCat.of PUnit)).ιChainComplex
        (R := ModuleCat.of R R) pointZeroSimplex) r) = r at h
    rw [h,hi,map_smul]
    change (pointZeroCochainEvaluation R φ) * r = r * (pointZeroCochainEvaluation R φ)
    exact mul_comm _ _
  
  exact congrArg (fun f => f.hom) he

 def pointZeroCochainEquiv :
    (((continuousCochainFunctor R).obj (op (TopCat.of PUnit))).X 0) ≃ₗ[R] R where
  toLinearMap := pointZeroCochainEvaluation R
  invFun := continuousConstantZeroCochain R (TopCat.of PUnit)
  left_inv := pointZeroCochain_constant_evaluation R
  right_inv := pointZeroCochainEvaluation_constant R
end CodexAIGC.MixedHodge.ContinuousSingular

