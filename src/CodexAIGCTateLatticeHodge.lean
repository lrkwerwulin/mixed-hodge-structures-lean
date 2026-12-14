import CodexAIGCTateComplexLattice
import CodexAIGCCoefficientPureCriterion

/-! The actual coefficient Tate lattice has Hodge type (-n,-n).
Its native complexification carries the concentrated Hodge filtration;
purity is derived directly from opposedness. -/
noncomputable section
namespace CodexAIGC.MixedHodge.TateComplexLattice
variable (R : Type*) [CommRing R] [Algebra R ℂ]

instance finiteCarrier (n : ℤ) : Module.Finite R (Carrier R n) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (period n))

variable [Algebra R ℝ] [IsScalarTower R ℝ ℂ]

def realPure (n : ℤ) :
    RealPureHodgeStructure (CoefficientRealification.Carrier R (Carrier R n)) (-2*n) where
  hodge := DecreasingFiltration.concentrated (-n)
  opposed := by
    intro p
    by_cases hp : p ≤ -n
    · have hq : ¬ (-2*n)-p+1 ≤ -n := by omega
      simpa only [DecreasingFiltration.concentrated, hp, hq, if_true, if_false,
        RealComplexification.conjSubmodule_bot] using
        (isCompl_top_bot : IsCompl
          (⊤ : Submodule ℂ (RealComplexification.Carrier
            (CoefficientRealification.Carrier R (Carrier R n)))) ⊥)
    · have hq : (-2*n)-p+1 ≤ -n := by omega
      simpa only [DecreasingFiltration.concentrated, hp, hq, if_true, if_false,
        RealComplexification.conjSubmodule_top] using
        (isCompl_bot_top : IsCompl
          (⊥ : Submodule ℂ (RealComplexification.Carrier
            (CoefficientRealification.Carrier R (Carrier R n)))) ⊤)

def hodge (n : ℤ) : CoefficientHodgeStructure R (Carrier R n) where
  realHodge := RealHodgeStructure.ofPure (realPure R n)

omit [IsScalarTower R ℝ ℂ] in
theorem hodge_isWeight (n : ℤ) : (hodge R n).IsWeight (-2*n) :=
  RealHodgeStructure.ofPure_isWeight (realPure R n)

@[simp] theorem hodge_step (n p : ℤ) :
    (hodge R n).hodge.step p = if p ≤ -n then ⊤ else ⊥ := by
  change ((RealHodgeStructure.ofPure (realPure R n)).hodge.step p).comap
    CoefficientRealification.complexEquiv.symm.toLinearMap = _
  rw [RealHodgeStructure.ofPure_hodge_step]
  by_cases hp : p ≤ -n
  · simp [realPure, DecreasingFiltration.concentrated, hp]
  · simpa only [realPure, DecreasingFiltration.concentrated, hp, if_false,
      Submodule.comap_bot] using
      LinearMap.ker_eq_bot.mpr CoefficientRealification.complexEquiv.symm.injective

end CodexAIGC.MixedHodge.TateComplexLattice
