import CodexAIGCDivisorialMeromorphicInverse
import CodexAIGCAnalyticDlog
import CodexAIGCDlogChartChange

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set Filter TopologicalSpace
open scoped Topology
attribute [local instance] Classical.propDecidable
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.HolomorphicCoordinateFunctions

namespace CodexAIGC.DivisorialDlogCoordinates

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {V : Opens X.space}
local notation "puncture" => (V ⊓ D.openComplement : Opens X.space)

def raw (a : HolomorphicFunction X V)
    (g : HolomorphicFunction X puncture) : HolomorphicForm X puncture 1 :=
  coefficientFormMultiply X puncture 1 g
    (formRestrict X Set.inter_subset_left 1 (holomorphicFunctionDerivative X V a))

theorem derivative (a : HolomorphicFunction X V) (e : Chart X) (z : Coordinates X)
    (hz : z ∈ chartDomain X V e) :
    (holomorphicFunctionDerivative X V a).val e z =
      ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates X) ℂ (0 : Fin 1)
        (fderiv ℂ (value e V a) z) := by
  let f := (holomorphicFunctionEquiv X V).symm a
  have he : f.val e = fun w => ContinuousAlternatingMap.constOfIsEmpty ℂ
      (Coordinates X) (Fin 0) (value e V a w) := by
    funext w
    ext v
    have hv : v = fun i : Fin 0 => Fin.elim0 i := Subsingleton.elim _ _
    rw [hv]
    rfl
  change (if z ∈ chartDomain X V e then extDeriv (f.val e) z else 0) = _
  rw [if_pos hz, he, extDeriv_constOfIsEmpty]

theorem formula (a : HolomorphicFunction X V) (g : HolomorphicFunction X puncture)
    (hg : ∀ y : puncture, g.val y = (a.val ⟨y.val, y.property.1⟩)⁻¹)
    (e : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X puncture e) :
    (raw (D := D) a g).val e z = DlogProductRule.value (value e V a) z := by
  have hzV : z ∈ chartDomain X V e :=
    ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  change (if h : z ∈ chartDomain X puncture e then
      g.val ⟨e.val.symm z, interior_subset h.2⟩ •
        (if z ∈ chartDomain X puncture e then (holomorphicFunctionDerivative X V a).val e z else 0)
      else 0) = _
  rw [dif_pos hz, if_pos hz, hg, derivative a e z hzV]
  have hv : value e V a z =
      a.val ⟨e.val.symm z, (interior_subset hz.2).1⟩ :=
    value_from_coordinates e V a z hzV
  exact congrArg (fun q : ℂ => q⁻¹ • ContinuousAlternatingMap.ofSubsingleton
    ℂ (Coordinates X) ℂ (0 : Fin 1) (fderiv ℂ (value e V a) z)) hv.symm

theorem closed (a : HolomorphicFunction X V) (g : HolomorphicFunction X puncture)
    (hg : ∀ y : puncture, g.val y = (a.val ⟨y.val, y.property.1⟩)⁻¹)
    (ha : ∀ y : V, y.val ∈ D.openComplement → a.val y ≠ 0) :
    formDerivative X puncture 1 (raw (D := D) a g) = 0 := by
  classical
  apply Subtype.ext
  funext e z
  change (if z ∈ chartDomain X puncture e then extDeriv ((raw (D := D) a g).val e) z else 0) = 0
  by_cases hz : z ∈ chartDomain X puncture e
  · have hV : z ∈ chartDomain X V e := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
    have hEq : (raw (D := D) a g).val e =ᶠ[𝓝 z] DlogProductRule.value (value e V a) := by
      filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
      exact formula a g hg e w hw
    have hn : value e V a z ≠ 0 := by
      rw [value_from_coordinates e V a z hV]
      exact ha _ (interior_subset hz.2).2
    rw [if_pos hz, hEq.extDeriv_eq]
    exact AnalyticDlog.closed _ _ (value_analytic e V a _ hV) hn
  · rw [if_neg hz]

end CodexAIGC.DivisorialDlogCoordinates

#print axioms CodexAIGC.DivisorialDlogCoordinates.formula
#print axioms CodexAIGC.DivisorialDlogCoordinates.closed
