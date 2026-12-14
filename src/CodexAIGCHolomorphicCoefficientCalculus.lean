import CodexAIGCHolomorphicFunctionComposition
import CodexAIGCExteriorScalarCommutator

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace Filter
open scoped Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.HolomorphicCoefficientCalculus
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} {V W : Opens X.space} {p : ℕ}

def value (f : HolomorphicFunction X V) (e : Chart X) (z : Coordinates X) : ℂ :=
  if hz : z ∈ chartDomain X V e then f.val ⟨e.val.symm z,interior_subset hz.2⟩ else 0

theorem value_analytic (f : HolomorphicFunction X V) (e : Chart X) :
    AnalyticOnNhd ℂ (value f e) (chartDomain X V e) := by
  obtain ⟨b,hb⟩ := f.property
  let E := (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Coordinates X) ℂ (Fin 0)).toContinuousLinearEquiv
  have han : AnalyticOnNhd ℂ (fun z => E.symm (b.val e z)) (chartDomain X V e) := by
    intro z hz
    exact E.symm.toContinuousLinearMap.analyticAt _ |>.comp (b.property.2 e z hz)
  apply AnalyticOnNhd.congr (e.val.isOpen_inter_preimage_symm isOpen_interior) han
  intro z hz
  change E.symm (b.val e z) = value f e z
  have hz' : z ∈ chartDomain X V e := hz
  rw [value,dif_pos hz']
  change b.val e z 0 = f.val ⟨e.val.symm z,interior_subset hz'.2⟩
  exact MixedHodge.HolomorphicFunctionComposition.value_in_chart X V f b hb e z hz'

theorem value_restrict (h : W ≤ V) (f : HolomorphicFunction X V) (e : Chart X)
    {z : Coordinates X} (hz : z ∈ chartDomain X W e) :
    value (functionRestrict X h f) e z = value f e z := by
  have hv : z ∈ chartDomain X V e := ⟨hz.1,interior_mono h hz.2⟩
  simp only [value,dif_pos hz,dif_pos hv]
  rfl

theorem value_restrict_eventually (h : W ≤ V) (f : HolomorphicFunction X V) (e : Chart X)
    {z : Coordinates X} (hz : z ∈ chartDomain X W e) :
    value (functionRestrict X h f) e =ᶠ[nhds z] value f e := by
  filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with y hy
  exact value_restrict h f e hy

theorem multiply_formula (f : HolomorphicFunction X V) (a : HolomorphicForm X V p)
    (e : Chart X) {z : Coordinates X} (hz : z ∈ chartDomain X V e) :
    (coefficientFormMultiply X V p f a).val e z = value f e z • a.val e z := by
  simp only [coefficientFormMultiply,value,dif_pos hz]

theorem multiply_eventually (f : HolomorphicFunction X V) (a : HolomorphicForm X V p)
    (e : Chart X) {z : Coordinates X} (hz : z ∈ chartDomain X V e) :
    (coefficientFormMultiply X V p f a).val e =ᶠ[nhds z]
      (fun y => value f e y • a.val e y) := by
  filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with y hy
  exact multiply_formula f a e hy

def commutator (f : HolomorphicFunction X V) (a : HolomorphicForm X V p) :
    HolomorphicForm X V (p+1) :=
  formDerivative X V p (coefficientFormMultiply X V p f a) -
    coefficientFormMultiply X V (p+1) f (formDerivative X V p a)

theorem commutator_formula (f : HolomorphicFunction X V) (a : HolomorphicForm X V p)
    (e : Chart X) {z : Coordinates X} (hz : z ∈ chartDomain X V e)
    (F : Coordinates X → ℂ) (hF : value f e =ᶠ[nhds z] F) :
    (commutator f a).val e z =
      extDeriv (fun y => F y • a.val e y) z - F z • extDeriv (a.val e) z := by
  have hm : (coefficientFormMultiply X V p f a).val e =ᶠ[nhds z]
      (fun y => F y • a.val e y) := by
    filter_upwards [multiply_eventually f a e hz,hF] with y hy hyF
    exact hy.trans (congrArg (fun r : ℂ => r • a.val e y) hyF)
  have hd := hm.extDeriv_eq (𝕜 := ℂ)
  change (if z ∈ chartDomain X V e then
      extDeriv ((coefficientFormMultiply X V p f a).val e) z else 0) -
    (coefficientFormMultiply X V (p+1) f (formDerivative X V p a)).val e z = _
  rw [if_pos hz,multiply_formula f (formDerivative X V p a) e hz,hd,hF.eq_of_nhds]
  change _ - F z • (if z ∈ chartDomain X V e then extDeriv (a.val e) z else 0) = _
  rw [if_pos hz]

end CodexAIGC.HolomorphicCoefficientCalculus
