import Mathlib.CategoryTheory.Whiskering
import CodexAIGCWeightedTateQuasiIso
import CodexAIGCComparisonFunctorTransport
import CodexAIGCComparisonMappedRealization

/-! Prepared, unverified: the actual graded weight reindexing dictionaries
are a natural isomorphism of bounded-complex functors. Their raw comparison
realizations commute for all vertices and both arrow orientations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K]

def weightReindexGradedBoundedIso (C : BoundedWeightedCochain K) (s a : ℤ) :
    (C.weightReindex s).graded a ≅ C.graded (a+s) where
  hom := (C.weighted.weightReindexGradedIso s a).hom
  inv := (C.weighted.weightReindexGradedIso s a).inv
  hom_inv_id := (C.weighted.weightReindexGradedIso s a).hom_inv_id
  inv_hom_id := (C.weighted.weightReindexGradedIso s a).inv_hom_id

def weightReindexGradedNatIso (s a : ℤ) :
    weightReindexFunctor (K:=K) s ⋙ gradedFunctor a ≅ gradedFunctor (a+s) :=
  NatIso.ofComponents (fun C => weightReindexGradedBoundedIso C s a) (by
    intro C D f
    exact (f.weightReindex_graded_square s a).symm)

variable {E : Type*} [Category E] {C D : BoundedWeightedCochain K}
theorem weightReindexComparison_graded_square
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) (s a : ℤ)
    (F : BoundedCochain (ModuleCat K) ⥤ E)
    (hL : (filteredQuasiIso (K:=K)).IsInvertedBy
      (weightReindexFunctor s ⋙ gradedFunctor a ⋙ F))
    (hR : (filteredQuasiIso (K:=K)).IsInvertedBy (gradedFunctor (a+s) ⋙ F)) :
    F.map (weightReindexGradedBoundedIso C s a).hom ≫
      b.realize (gradedFunctor (a+s) ⋙ F) hR =
      b.realize (weightReindexFunctor s ⋙ gradedFunctor a ⋙ F) hL ≫
        F.map (weightReindexGradedBoundedIso D s a).hom :=
  PseudoMorphism.realize_naturality b
    (Functor.whiskerRight (weightReindexGradedNatIso (K:=K) s a).hom F) hL hR

end CodexAIGC.MixedHodge.BoundedWeightedCochain