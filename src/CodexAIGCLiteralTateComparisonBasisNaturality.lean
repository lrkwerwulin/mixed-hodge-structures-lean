import Mathlib.CategoryTheory.Whiskering
import CodexAIGCLiteralTateWeightedComparison
import CodexAIGCComparisonFunctorTransport

/-! Prepared, unverified: the complete literal tensor kappa realization
commutes with its genuine basis normalization. This is derived for arbitrary
raw diagrams, including backwards tails, before the augmentation counit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RationalTateTensor
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra ℚ K]
  {C D : BoundedWeightedCochain K} {E : Type*} [Category E]

theorem weightedComparison_basis_square
    (b : PseudoMorphism (BoundedWeightedCochain.filteredQuasiIso (K:=K)) C D)
    (k : ℤ) (F : BoundedWeightedCochain K ⥤ E)
    (hF : (BoundedWeightedCochain.filteredQuasiIso (K:=K)).IsInvertedBy F) :
    F.map (boundedBasisIso C k).hom ≫
      (b.map (BoundedWeightedCochain.weightReindexFunctor (2*k))
        (fun f hf => BoundedWeightedCochain.weightReindex_filteredQuasiIso f hf (2*k))).realize F hF =
      (b.map (weightedFunctor k)
        (fun f hf => weightedFunctor_filteredQuasiIso f hf k)).realize F hF ≫
          F.map (boundedBasisIso D k).hom := by
  let hL : (BoundedWeightedCochain.filteredQuasiIso (K:=K)).IsInvertedBy
      (weightedFunctor k ⋙ F) := by
    intro X Y f hf
    exact hF _ (weightedFunctor_filteredQuasiIso f hf k)
  let hS : (BoundedWeightedCochain.filteredQuasiIso (K:=K)).IsInvertedBy
      (BoundedWeightedCochain.weightReindexFunctor (2*k) ⋙ F) := by
    intro X Y f hf
    exact hF _ (BoundedWeightedCochain.weightReindex_filteredQuasiIso f hf (2*k))
  rw [PseudoMorphism.realize_map (weightedFunctor k)
      (fun f hf => weightedFunctor_filteredQuasiIso f hf k) F hF hL,
    PseudoMorphism.realize_map (BoundedWeightedCochain.weightReindexFunctor (2*k))
      (fun f hf => BoundedWeightedCochain.weightReindex_filteredQuasiIso f hf (2*k)) F hF hS]
  exact PseudoMorphism.realize_naturality b
    (Functor.whiskerRight (weightedBasisNatIso (K:=K) k).hom F) hL hS

end CodexAIGC.MixedHodge.RationalTateTensor