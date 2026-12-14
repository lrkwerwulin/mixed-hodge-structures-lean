import CodexAIGCHolomorphicCoefficientCalculus
import CodexAIGCRegularLogarithmicPole
import CodexAIGCSimplePoleAddition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace Filter
open scoped Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.SimplePoleCoefficient
open MixedHodge.PetersSteenbrink.Ch04 HolomorphicCoefficientCalculus
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) (f : HolomorphicFunction X V)
    (a : HolomorphicForm X (V ⊓ D.openComplement : Opens X.space) p)

theorem multiply (ha : HasSimplePole D V p a) :
    HasSimplePole D V p (coefficientFormMultiply X (V ⊓ D.openComplement) p
      (functionRestrict X inf_le_left f) a) := by
  intro x hx
  obtain ⟨c,b,hb⟩ := ha x hx
  let U : Opens X.space := V ⊓ ⟨c.chart.val.source,c.chart.val.open_source⟩
  let fu := functionRestrict X (show U ≤ V from inf_le_left) f
  let fa := functionRestrict X (show V ⊓ D.openComplement ≤ V from inf_le_left) f
  refine ⟨c,coefficientFormMultiply X U p fu b,?_⟩
  intro z hz
  have hzU : z ∈ chartDomain X U c.chart :=
    ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  have hzA : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart :=
    ⟨hz.1,interior_mono (show (V : Set X.space) ∩ c.chart.val.source ∩ D.openComplement ⊆
      (V : Set X.space) ∩ D.openComplement from fun y hy => ⟨hy.1.1,hy.2⟩) hz.2⟩
  rw [multiply_formula fu b c.chart hzU,hb z hz,multiply_formula fa a c.chart hzA]
  have hv : value fu c.chart z = value fa c.chart z :=
    (value_restrict inf_le_left f c.chart hzU).trans
      (value_restrict inf_le_left f c.chart hzA).symm
  rw [hv,smul_comm]

theorem commutator_pole (ha : HasSimplePole D V p a) :
    HasSimplePole D V (p+1)
      (HolomorphicCoefficientCalculus.commutator (X := X) (V := V ⊓ D.openComplement) (p := p) (functionRestrict X (show V ⊓ D.openComplement ≤ V from inf_le_left) f) a) := by
  intro x hx
  obtain ⟨c,b,hb⟩ := ha x hx
  let U : Opens X.space := V ⊓ ⟨c.chart.val.source,c.chart.val.open_source⟩
  let fu := functionRestrict X (show U ≤ V from inf_le_left) f
  let fa := functionRestrict X (show V ⊓ D.openComplement ≤ V from inf_le_left) f
  refine ⟨c,HolomorphicCoefficientCalculus.commutator (X := X) (V := U) (p := p) fu b,?_⟩
  intro z hz
  have hzU : z ∈ chartDomain X U c.chart :=
    ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  have hzA : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart :=
    ⟨hz.1,interior_mono (show (V : Set X.space) ∩ c.chart.val.source ∩ D.openComplement ⊆
      (V : Set X.space) ∩ D.openComplement from fun y hy => ⟨hy.1.1,hy.2⟩) hz.2⟩
  have hzV : z ∈ chartDomain X V c.chart :=
    ⟨hz.1,interior_mono (show (U : Set X.space) ⊆ V from inf_le_left) hzU.2⟩
  let F := value f c.chart
  have hU : value fu c.chart =ᶠ[nhds z] F :=
    value_restrict_eventually inf_le_left f c.chart hzU
  have hA : value fa c.chart =ᶠ[nhds z] F :=
    value_restrict_eventually inf_le_left f c.chart hzA
  have hba : b.val c.chart =ᶠ[nhds z]
      (fun y => localEquation c y • a.val c.chart y) := by
    filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with y hy
    exact hb y hy
  have hfb : (fun y => F y • b.val c.chart y) =ᶠ[nhds z]
      (fun y => F y • (localEquation c y • a.val c.chart y)) := by
    filter_upwards [hba] with y hy
    rw [hy]
  rw [commutator_formula (X := X) (V := U) (p := p) fu b c.chart hzU F hU,
    commutator_formula (X := X) (V := V ⊓ D.openComplement) (p := p) fa a c.chart hzA F hA,hfb.extDeriv_eq,hba.extDeriv_eq]
  exact ExteriorScalarCommutator.linearity
    ((value_analytic f c.chart z hzV).differentiableAt)
    ((RegularLogarithmicPole.equation_analytic c z).differentiableAt)
    ((a.property.2 c.chart z hzA).differentiableAt)

theorem logarithmic (ha : a ∈ logarithmicFormSubmodule D V p) :
    coefficientFormMultiply X (V ⊓ D.openComplement) p
      (functionRestrict X inf_le_left f) a ∈ logarithmicFormSubmodule D V p := by
  refine ⟨multiply D V p f a ha.1,?_⟩
  let fa := functionRestrict X (show V ⊓ D.openComplement ≤ V from inf_le_left) f
  have he : formDerivative X (V ⊓ D.openComplement : Opens X.space) p
      (coefficientFormMultiply X (V ⊓ D.openComplement) p fa a) =
      HolomorphicCoefficientCalculus.commutator fa a + coefficientFormMultiply X (V ⊓ D.openComplement) (p+1) fa
        (formDerivative X (V ⊓ D.openComplement : Opens X.space) p a) := by
    simp only [HolomorphicCoefficientCalculus.commutator]
    abel
  change HasSimplePole D V (p+1)
    (formDerivative X (V ⊓ D.openComplement : Opens X.space) p
      (coefficientFormMultiply X (V ⊓ D.openComplement) p fa a))
  rw [he]
  exact SimplePoleAddition.add D V (p+1) _ _ (commutator_pole D V p f a ha.1)
    (multiply D V (p+1) f _ ha.2)

end CodexAIGC.SimplePoleCoefficient
