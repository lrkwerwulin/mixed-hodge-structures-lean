import CodexAIGCSimplePoleFixedChartProbe
import CodexAIGCStacksLogCoefficientDivision

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology
open Filter ContinuousAlternatingMap
namespace CodexAIGC.StacksLogLocalGenerationProbe
open MixedHodge.PetersSteenbrink.Ch04 CoordinatePoleIdentity
attribute [local instance] Classical.propDecidable

def branches {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) : Finset (Fin X.dimension) :=
  Finset.univ.image (fun j : Fin c.branches => Fin.castLE c.branches_le j)

theorem product_branches {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) (z : Coordinates X) :
    product (branches c) z = localEquation c z := by
  unfold product branches localEquation
  rw [Finset.prod_image]
  intro a _ b _ hab
  apply Fin.ext
  exact congrArg (fun j : Fin X.dimension => j.val) hab

/-- For an original Chapter IV logarithmic form (both simple-pole conditions),
the holomorphic pole extension has coefficients divisible by the omitted branches.
No local-generation or coefficient-divisibility hypothesis is added. -/
theorem coefficient_divisibility {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : TopologicalSpace.Opens X.space) (p : ℕ) (a : LogarithmicForm D V p)
    (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∃ B : Coordinates X → Alt X p, AnalyticAt ℂ B (c.chart.val x) ∧
      (∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 →
        B z = localEquation c z • a.val.val c.chart z) ∧
      ∀ J : Fin p → Fin X.dimension,
        ∃ g : Coordinates X → ℂ, AnalyticAt ℂ g (c.chart.val x) ∧
          ∀ᶠ z in 𝓝 (c.chart.val x), B z (fun j => Pi.single (J j) 1) =
            (∏ i ∈ (branches c).filter (fun i => i ∉ Set.range J), z i) * g z := by
  obtain ⟨B,hB,hBA⟩ := SimplePoleFixedChartProbe.extension D V p a.val a.property.1 x hx c
  obtain ⟨C,hC,hCA⟩ := SimplePoleFixedChartProbe.extension D V (p+1)
    (formDerivative X ((V : Set X.space) ∩ D.openComplement) p a.val) a.property.2 x hx c
  have hA := SimplePoleFixedChartProbe.analytic_off D V p a.val x hx c
  have hCA' : ∀ᶠ z in 𝓝 (c.chart.val x), product (branches c) z ≠ 0 →
      C z = product (branches c) z • extDeriv (a.val.val c.chart) z := by
    filter_upwards [hCA,SimplePoleFixedChartProbe.nonzero_domain D V x hx c]
      with z hCz hDz hn
    have hn' : localEquation c z ≠ 0 := by simpa only [product_branches] using hn
    rw [hCz hn',product_branches]
    congr 1
    change (if z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart
      then extDeriv (a.val.val c.chart) z else 0) = _
    rw [if_pos (hDz hn')]
  have hA' : ∀ᶠ z in 𝓝 (c.chart.val x), product (branches c) z ≠ 0 →
      AnalyticAt ℂ (a.val.val c.chart) z := by
    simpa only [product_branches] using hA
  have hBA' : ∀ᶠ z in 𝓝 (c.chart.val x), product (branches c) z ≠ 0 →
      B z = product (branches c) z • a.val.val c.chart z := by
    simpa only [product_branches] using hBA
  have hId := CoordinatePoleIdentity.identity (branches c) (c.chart.val x)
    (a.val.val c.chart) B C hB hC hA' hBA' hCA'
  refine ⟨B,hB,hBA,?_⟩
  intro J
  exact StacksLogCoefficientDivision.coefficient_division (branches c) (c.chart.val x)
    B C hB hId J

end CodexAIGC.StacksLogLocalGenerationProbe
