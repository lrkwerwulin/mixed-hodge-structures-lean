import CodexAIGCGenericComparisonStableVertices

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K]

theorem pseudo_page_stability_square {C D : BoundedWeightedCochain K}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) (t : ℕ) (a n : ℤ)
    (hC : StableAt (t+1) a n C) (hTail : b.tail.AllObjects (StableAt (t+1) a n)) :
    (C.weighted.pageStabilityEquiv (t+1) a n hC.1 hC.2).toModuleIso.hom ≫
      b.realize (stablePageFunctor a n) (filteredQuasiIso_inverted_stablePage a n) =
    b.realize (spectralPageFunctor (t+1) a n) (filteredQuasiIso_inverted_spectralPage t a n) ≫
      (D.weighted.pageStabilityEquiv (t+1) a n
        (b.tail.allObjects_target hTail).1 (b.tail.allObjects_target hTail).2).toModuleIso.hom := by
  let τ := fun X : BoundedWeightedCochain K => fun h : StableAt (t+1) a n X =>
    (X.weighted.pageStabilityEquiv (t+1) a n h.1 h.2).toModuleIso.hom
  have hn : ∀ {X Y : BoundedWeightedCochain K} (f : X ⟶ Y)
      (hX : StableAt (t+1) a n X) (hY : StableAt (t+1) a n Y),
      (spectralPageFunctor (t+1) a n).map f ≫ τ Y hY =
        τ X hX ≫ (stablePageFunctor a n).map f := by
    intro X Y f hX hY
    apply ModuleCat.hom_ext
    exact f.pageStabilityEquiv_natural (t+1) a n hX.1 hX.2 hY.1 hY.2
  have ht := b.tail.toIso_local_naturality (StableAt (t+1) a n) τ hn
    (filteredQuasiIso_inverted_spectralPage t a n)
    (filteredQuasiIso_inverted_stablePage a n) hTail
  change τ C hC ≫ b.realize (stablePageFunctor a n) _ =
    b.realize (spectralPageFunctor (t+1) a n) _ ≫ τ D (b.tail.allObjects_target hTail)
  unfold PseudoMorphism.realize
  rw [← Category.assoc,← hn b.first hC (b.tail.allObjects_source hTail),Category.assoc,ht]
  exact (Category.assoc _ _ _).symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain