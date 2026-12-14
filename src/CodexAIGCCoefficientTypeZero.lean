import CodexAIGCCoefficientPureCriterion
import CodexAIGCCoefficientHodgeCategories

/-! Every finite original coefficient module has its actual type-(0,0)
Hodge structure, and every original linear map between these objects is
an actual Hodge morphism. No Noetherian hypothesis is used. -/
noncomputable section
namespace CodexAIGC.MixedHodge.CoefficientTypeZero
variable (R V : Type*) [CommRing R] [Algebra R ℝ]
  [AddCommGroup V] [Module R V] [Module.Finite R V]

def realPure : RealPureHodgeStructure (CoefficientRealification.Carrier R V) 0 where
  hodge := DecreasingFiltration.concentrated 0
  opposed := by
    intro p
    by_cases hp : p ≤ 0
    · have hq : ¬ 0-p+1 ≤ 0 := by omega
      simpa only [DecreasingFiltration.concentrated, hp, hq, if_true, if_false,
        RealComplexification.conjSubmodule_bot] using
        (isCompl_top_bot : IsCompl
          (⊤ : Submodule ℂ (RealComplexification.Carrier
            (CoefficientRealification.Carrier R V))) ⊥)
    · have hq : 0-p+1 ≤ 0 := by omega
      simpa only [DecreasingFiltration.concentrated, hp, hq, if_true, if_false,
        RealComplexification.conjSubmodule_top] using
        (isCompl_bot_top : IsCompl
          (⊥ : Submodule ℂ (RealComplexification.Carrier
            (CoefficientRealification.Carrier R V))) ⊤)

def hodge : CoefficientHodgeStructure R V where
  realHodge := RealHodgeStructure.ofPure (realPure R V)

theorem isWeight : (hodge R V).IsWeight 0 :=
  RealHodgeStructure.ofPure_isWeight (realPure R V)

@[simp] theorem real_hodge_step (p : ℤ) :
    (hodge R V).realHodge.hodge.step p = if p ≤ 0 then ⊤ else ⊥ :=
  RealHodgeStructure.ofPure_hodge_step (realPure R V) p

def object : CoefficientHodgeCat R where
  carrier := ModuleCat.of R V
  hodge := hodge R V

variable {R V} {U : Type*} [AddCommGroup U] [Module R U] [Module.Finite R U]

def map (f : V →ₗ[R] U) : CoefficientHodgeMorphism (hodge R V) (hodge R U) :=
  CoefficientHodgeMorphism.ofRealFiltered 0 (isWeight R V) (isWeight R U) f (by
    intro p
    rw [real_hodge_step, real_hodge_step]
    by_cases hp : p ≤ 0
    · simp only [hp, if_true]
      exact le_top
    · simp only [hp, if_false, Submodule.map_bot]
      exact le_rfl)

@[simp] theorem map_linear (f : V →ₗ[R] U) : (map f).linear = f := rfl

end CodexAIGC.MixedHodge.CoefficientTypeZero
