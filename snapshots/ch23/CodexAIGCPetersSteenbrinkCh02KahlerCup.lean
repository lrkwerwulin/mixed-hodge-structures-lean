import CodexAIGCPetersSteenbrinkCh04GysinFoundations
import CodexAIGCPetersSteenbrinkCh02KahlerHodgeStatements

/-! The cup product and trace used in Example 2.10, specified by the
existing normalized de Rham comparison and complex-oriented integration. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open scoped Manifold ContDiff TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Ch04 NativeModuleSheaves TopologicalSpace ManifoldDifferentialForms

variable (X : AnalyticManifold)

local instance : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ, Coordinates X)) ∞ X.space := atlasRealManifold X

/-- The global smooth complex-valued representative of the given real
Kähler form, with its value in the chosen tangent coordinates. -/
theorem exists_kahlerSmoothRepresentative (metric : KahlerForm X) :
    ∃ a : SmoothForms X ⊤ 2, smoothD X ⊤ 2 a = 0 ∧
      ∀ (x : (⊤ : Opens X.space)) (v : Fin 2 → Coordinates X),
        let e := selectedAtlasChart X x.val
        a x v = (metric.form e (e.val x.val) v : ℂ) := by
  sorry

def complexKahlerClass (metric : KahlerForm X) : ordinaryCohomology ℂ X.space 2 :=
  let h := exists_kahlerSmoothRepresentative X metric
  deRhamClass X 2 (Classical.choose h) (Classical.choose_spec h).1

variable (K : Type) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

abbrev KahlerBetti (k : ℕ) := ordinaryCohomology K X.space (k : ℤ)

/-- Complexification of the actual map of constant coefficient sheaves. -/
def kahlerCoefficientComparison (k : ℕ) :
    ℂ ⊗[K] KahlerBetti X K k →ₗ[ℂ] KahlerBetti X ℂ k :=
  (ordinaryCoefficientComparison X.space (algebraMap K ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := K)) k).hom.comp
    (NativeScalarExtension.tensorEquiv (S := ℂ) (KahlerBetti X K k)).symm.toLinearMap

def kahlerCoefficientImage (k : ℕ) (x : KahlerBetti X K k) : KahlerBetti X ℂ k :=
  kahlerCoefficientComparison X K k (1 ⊗ₜ[K] x)

variable [CompactSpace X.space]

theorem kahlerCoefficientComparison_bijective (k : ℕ) :
    Function.Bijective (kahlerCoefficientComparison X K k) := by
  sorry

theorem kahlerBetti_finite (k : ℕ) : FiniteDimensional K (KahlerBetti X K k) := by
  sorry

/-- The ordinary coefficient cup product is characterized on all
closed smooth representatives through the canonical comparisons. -/
theorem exists_kahlerCup (p q : ℕ) :
    ∃! cup : KahlerBetti X K p →ₗ[K] KahlerBetti X K q →ₗ[K] KahlerBetti X K (p+q),
      ∀ (x : KahlerBetti X K p) (y : KahlerBetti X K q)
        (a : SmoothForms X ⊤ p) (b : SmoothForms X ⊤ q)
        (ha : smoothD X ⊤ p a = 0) (hb : smoothD X ⊤ q b = 0)
        (hw : smoothD X ⊤ (p+q) (smoothWedge X ⊤ a b) = 0),
        deRhamClass X p a ha = kahlerCoefficientImage X K p x →
        deRhamClass X q b hb = kahlerCoefficientImage X K q y →
        kahlerCoefficientImage X K (p+q) (cup x y) =
          deRhamClass X (p+q) (smoothWedge X ⊤ a b) hw := by
  sorry

def kahlerCup (p q : ℕ) := Classical.choose (exists_kahlerCup X K p q)

/-- The trace has value given by integration in actual oriented charts,
so it is normalized even when X has several connected components. -/
theorem exists_kahlerTrace :
    ∃! trace : KahlerBetti X K (2*X.dimension) →ₗ[K] K,
      ∀ (x : KahlerBetti X K (2*X.dimension)) (a : SmoothForms X ⊤ (2*X.dimension))
        (h : smoothD X ⊤ (2*X.dimension) a = 0),
        deRhamClass X (2*X.dimension) a h = kahlerCoefficientImage X K (2*X.dimension) x →
        algebraMap K ℂ (trace x) = integrateTop X a := by
  sorry

def kahlerTrace := Classical.choose (exists_kahlerTrace X K)

/-- Formula (II–2), normalized in the actual Tate line. Integration
gives an isomorphism for a connected compact complex manifold. -/
theorem example_2_2_topTateTrace [ConnectedSpace X.space] :
    ∃! t : KahlerBetti X ℝ (2*X.dimension) ≃ₗ[ℝ] TateComplexLattice.Carrier ℝ (-(X.dimension : ℤ)),
      ∀ x : KahlerBetti X ℝ (2*X.dimension),
        (t x : ℂ) = TateComplexLattice.period (-(X.dimension : ℤ)) * (kahlerTrace X ℝ x : ℂ) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
