import CodexAIGCCoefficientPureCriterion
import CodexAIGCCoefficientHodgeNumbers

/-! Source Definition 2.1 and Proposition 2.4 specialized to an actual
subring of the real numbers. No additional condition on its finite module
or on descent of weight parts is imposed. -/
noncomputable section
namespace CodexAIGC.MixedHodge

abbrev SubringHodgeStructure (R : Subring ℝ) (V : Type*)
    [AddCommGroup V] [Module R V] [Module.Finite R V] :=
  CoefficientHodgeStructure R V

abbrev SubringHodgeMorphism {R : Subring ℝ} {V U : Type*}
    [AddCommGroup V] [Module R V] [Module.Finite R V]
    [AddCommGroup U] [Module R U] [Module.Finite R U]
    (H : SubringHodgeStructure R V) (G : SubringHodgeStructure R U) :=
  CoefficientHodgeMorphism H G

namespace SubringHodgeMorphism
variable {R : Subring ℝ} {V U : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : SubringHodgeStructure R V} {G : SubringHodgeStructure R U}

def ofFiltered (k : ℤ) (hH : H.IsWeight k) (hG : G.IsWeight k)
    (f : V →ₗ[R] U) (hf : H.hodge.Preserves G.hodge (f.baseChange ℂ)) :
    SubringHodgeMorphism H G := CoefficientHodgeMorphism.ofFiltered k hH hG f hf

end SubringHodgeMorphism

end CodexAIGC.MixedHodge
