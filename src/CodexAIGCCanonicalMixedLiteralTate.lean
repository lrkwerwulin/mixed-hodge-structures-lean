import CodexAIGCFieldMixedTateShift
import CodexAIGCCanonicalRationalization
import CodexAIGCFieldMixedTransport
import CodexAIGCIntegerTateTensorFunctor

/-! Independent literal retained-R Tate mixed structure. Its original carrier
is V tensor_Z Z(2pi i)^k, so torsion is retained. Its actual K rationalization
has W/F shifts transported through the genuine rank-one basis dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CanonicalMixedTate
open CategoryTheory
variable (R : Subring ℝ) (k : ℤ) (V : Type*) [AddCommGroup V] [Module R V]

abbrev Carrier := (IntegerTateTensor.moduleFunctor R k).obj (ModuleCat.of R V)

instance finiteCarrier [Module.Finite R V] : Module.Finite R (Carrier R k V) :=
  Module.Finite.equiv (IntegerTateTensor.basisEquiv R k (ModuleCat.of R V)).symm

variable [CanonicalRationalization.HasField R]

def basisFieldEquiv :
    CanonicalRationalization.Carrier R ⊗[R] Carrier R k V ≃ₗ[CanonicalRationalization.Carrier R]
      CanonicalRationalization.Carrier R ⊗[R] V :=
  (IntegerTateTensor.basisEquiv R k (ModuleCat.of R V)).baseChange R
    (CanonicalRationalization.Carrier R) _ _

variable [IsNoetherianRing R] [Module.Finite R V]

def literalTate (H : CanonicalRationalization.MixedHodgeStructure R V) :
    CanonicalRationalization.MixedHodgeStructure R (Carrier R k V) where
  fieldHodge := (H.fieldHodge.tateShift k).transport (basisFieldEquiv R k V)

omit [IsNoetherianRing R] in
theorem literalTate_field_weight_step (H : CanonicalRationalization.MixedHodgeStructure R V)
    (n : ℤ) : ((literalTate R k V H).weight.step n) =
    (H.weight.step (n+2*k)).comap (basisFieldEquiv R k V).toLinearMap := rfl

omit [IsNoetherianRing R] in
theorem literalTate_field_hodge_step (H : CanonicalRationalization.MixedHodgeStructure R V)
    (p : ℤ) : ((literalTate R k V H).fieldHodge.hodge.step p) =
    (H.fieldHodge.hodge.step (p+k)).comap ((basisFieldEquiv R k V).toLinearMap.baseChange ℂ) := rfl

end CodexAIGC.MixedHodge.CanonicalMixedTate
