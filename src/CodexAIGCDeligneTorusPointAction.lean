import CodexAIGCComplexDeligneTorusBigrading
import CodexAIGCDeligneTorusPointEvaluation

/-! The point action is obtained by evaluating the actual coaction. Its
group laws and invertibility follow from the weight decomposition already
derived from coassociativity and the counit, rather than an assumed action. -/
noncomputable section
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
namespace Representation

def pointActionLinear (D : Representation (V := V)) (z : Points) : V →ₗ[ℂ] V :=
  (TensorProduct.lid ℂ V).toLinearMap.comp
    (((evaluation z).toLinearMap.rTensor V).comp D.coaction)

theorem pointActionLinear_on_weight (D : Representation (V := V)) (z : Points)
    (i : ℤ × ℤ) (x : V) (hx : x ∈ D.weightSpace i) :
    D.pointActionLinear z x = evaluation z (SplitTorus.character ℂ (ℤ × ℤ) i) • x := by
  simp [pointActionLinear, (D.mem_weightSpace i x).mp hx]

theorem pointActionLinear_one (D : Representation (V := V)) :
    D.pointActionLinear 1 = LinearMap.id := by
  apply InternalFamily.linear_ext D.weightSpace D.weightSpaces_internal
  intro i x
  simpa using D.pointActionLinear_on_weight 1 i x x.property

theorem pointActionLinear_mul (D : Representation (V := V)) (z t : Points) :
    D.pointActionLinear (z*t) = (D.pointActionLinear z).comp (D.pointActionLinear t) := by
  apply InternalFamily.linear_ext D.weightSpace D.weightSpaces_internal
  intro i x
  simp only [LinearMap.comp_apply, D.pointActionLinear_on_weight t i x x.property,
    map_smul, D.pointActionLinear_on_weight z i x x.property,
    D.pointActionLinear_on_weight (z*t) i x x.property, evaluation_mul_character]
  rw [smul_smul, mul_comm]

def pointActionEquiv (D : Representation (V := V)) (z : Points) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofLinear (D.pointActionLinear z) (D.pointActionLinear z⁻¹)
    (by rw [← pointActionLinear_mul, mul_inv_cancel, pointActionLinear_one])
    (by rw [← pointActionLinear_mul, inv_mul_cancel, pointActionLinear_one])

def pointAction (D : Representation (V := V)) : Points →* (V ≃ₗ[ℂ] V) where
  toFun := D.pointActionEquiv
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    exact D.pointActionLinear_one
  map_mul' z t := by
    apply LinearEquiv.toLinearMap_injective
    exact D.pointActionLinear_mul z t

theorem pointAction_on_component (D : Representation (V := V)) (z : Points)
    (p q : ℤ) (x : V) (hx : x ∈ D.component (p,q)) :
    D.pointAction z x = ((z.1 : ℂ)^(-p) * (z.2 : ℂ)^(-q)) • x := by
  change D.pointActionLinear z x = _
  simpa only [evaluation_character] using
    D.pointActionLinear_on_weight z (-p,-q) x hx

end Representation
end CodexAIGC.MixedHodge.ComplexDeligneTorus
