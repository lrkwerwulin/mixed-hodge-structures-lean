import CodexAIGCPetersSteenbrinkCh01KahlerStatements

/-! Holomorphic functoriality on the actual de Rham quotient. The map
is fixed on every closed representative by the actual manifold derivative,
so an arbitrary linear map cannot be substituted for pullback. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
open CodexAIGC.Voisin Ch02 Ch03 Ch04 Ch05 Ch06
open Ch06.CanonicalPureDeRhamClasses
open CodexAIGC.MixedHodge.ManifoldDifferentialForms

variable {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ X]
  [ChartedSpace (Fin m → ℂ) Y] [IsManifold 𝓘(ℂ,Fin m → ℂ) ∞ Y]
  [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]
local notation "IX" => 𝓘(ℂ,Fin n → ℂ)
local notation "IY" => 𝓘(ℂ,Fin m → ℂ)
local notation "JX" => realModelWithCorners IX
local notation "JY" => realModelWithCorners IY
local instance : IsManifold JX ∞ X := complex_manifold_real_isManifold IX
local instance : IsManifold JY ∞ Y := complex_manifold_real_isManifold IY

def statement_1_11 (f : X → Y) (_hf : ContMDiff IX IY ∞ f)
    (hX : ComplexMetricData (n := n) (M := X))
    (hY : ComplexMetricData (n := m) (M := Y)) (k : ℕ) : Prop :=
  isKahler (n := n) (M := X) hX → isKahler (n := m) (M := Y) hY →
  ∃ F : SmoothComplexDeRhamCohomology (M := Y) JY k →ₗ[ℂ]
      SmoothComplexDeRhamCohomology (M := X) JX k,
    (∀ α : smoothComplexClosedForms (M := Y) JY k,
      ∃ β : smoothComplexClosedForms (M := X) JX k,
        (∀ x : X, β.val x = (α.val (f x)).compContinuousLinearMap (mfderiv JX JY f x)) ∧
        F (smoothComplexDeRhamClass (M := Y) JY k α) =
          smoothComplexDeRhamClass (M := X) JX k β) ∧
    (∀ i : Fin (k+1),
      (hodgePiece (n := m) (M := Y) k i).map F ≤ hodgePiece (n := n) (M := X) k i)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
