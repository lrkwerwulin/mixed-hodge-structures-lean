import CodexAIGCComparisonMappedComposition
import CodexAIGCGenericWeightedComparisonForget
import CodexAIGCCoefficientAugmentedCohomologyAdjoint

/-! Prepared: actual weighted scalar comparison forgets to the original
flatly extended raw comparison; no counit is declared a quasi-isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {C D : BoundedWeightedCochain K}

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarComparison_forget (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) :
    forgetComparison (b.map scalarWeightedFunctor
      (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)) =
    extendPseudoMorphism (algebraMap K ℂ)
      (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ))
      (forgetComparison b) := by
  let hS := fun {X Y : BoundedWeightedCochain K} (g : X ⟶ Y) (hg : filteredQuasiIso g) =>
    scalarWeightedMap_filteredQuasiIso g hg
  let hQ := fun {X Y : BoundedWeightedCochain ℂ} (g : X ⟶ Y) (hg : filteredQuasiIso g) =>
    unfiltered_quasiIso_of_filtered g hg
  let hF := fun {X Y : BoundedWeightedCochain K} (g : X ⟶ Y) (hg : filteredQuasiIso g) =>
    unfiltered_quasiIso_of_filtered g hg
  let hf := RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ)
  let hE := fun {X Y : Comparison.BoundedCochain (ModuleCat K)} (g : X ⟶ Y)
    (hg : Comparison.BoundedCochain.quasiIso (ModuleCat K) g) =>
      extendBoundedCochain_quasiIso (algebraMap K ℂ) hf g hg
  let hGF : ∀ {X Y : BoundedWeightedCochain K} (g : X ⟶ Y), filteredQuasiIso g →
      Comparison.BoundedCochain.quasiIso (ModuleCat ℂ) ((scalarWeightedFunctor ⋙ forget).map g) :=
    fun g hg => hQ (scalarWeightedFunctor.map g) (hS g hg)
  have h₁ := b.map_composition scalarWeightedFunctor hS forget hQ hGF
  have h₂ := b.map_composition forget hF (extendBoundedCochain (algebraMap K ℂ)) hE hGF
  exact h₁.trans h₂.symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain