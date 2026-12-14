import CodexAIGCComparisonFunctorTransport
import CodexAIGCGenericSpectralPageFunctors

/-! Prepared and unverified: the genuine next-page homology dictionary is
natural for every actual weighted chain map. No scalar counit is inverted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] {C D : BoundedWeightedCochain K}

def spectralShortHomologyMapData (f : C ⟶ D) (r : ℕ) (a n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((spectralPageShortFunctor r a n).map f)
      (C.weighted.pageShortComplex r a n).moduleCatLeftHomologyData
      (D.weighted.pageShortComplex r a n).moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (f.pageCyclesMap r a n)
  φH := ModuleCat.ofHom (f.pageCohomologyMap r a n)
  commi := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  commf' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact f.pageCyclesMap_incoming r a n x
  commπ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

theorem nextPageHomologyIso_natural (f : C ⟶ D) (r : ℕ) (a n : ℤ) :
    (spectralPageFunctor (r+1) a n).map f ≫
      (D.weighted.nextPageHomologyIso r a n).hom =
    (C.weighted.nextPageHomologyIso r a n).hom ≫
      ShortComplex.homologyMap ((spectralPageShortFunctor r a n).map f) := by
  let eC := C.weighted.nextPageEquiv r a n
  let eD := D.weighted.nextPageEquiv r a n
  let qC := (C.weighted.pageShortComplex r a n).moduleCatHomologyIso
  let qD := (D.weighted.pageShortComplex r a n).moduleCatHomologyIso
  have hC : (C.weighted.nextPageHomologyIso r a n).hom ≫ qC.hom = eC.toModuleIso.hom := by
    change (eC.toModuleIso.hom ≫ qC.inv) ≫ qC.hom = eC.toModuleIso.hom
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hD : (D.weighted.nextPageHomologyIso r a n).hom ≫ qD.hom = eD.toModuleIso.hom := by
    change (eD.toModuleIso.hom ≫ qD.inv) ≫ qD.hom = eD.toModuleIso.hom
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hn : (spectralPageFunctor (r+1) a n).map f ≫ eD.toModuleIso.hom =
      eC.toModuleIso.hom ≫ ModuleCat.ofHom (f.pageCohomologyMap r a n) := by
    apply ModuleCat.hom_ext
    exact f.nextPageEquiv_natural r a n
  have hh := (spectralShortHomologyMapData f r a n).homologyMap_comm
  apply (cancel_mono qD.hom).mp
  have h₁ := congrArg (fun q => (spectralPageFunctor (r+1) a n).map f ≫ q) hD
  have h₂ := congrArg (fun q => q ≫ ModuleCat.ofHom (f.pageCohomologyMap r a n)) hC
  have h₃ := congrArg (fun q => (C.weighted.nextPageHomologyIso r a n).hom ≫ q) hh
  simp only [Category.assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (hn.trans (h₂.symm.trans h₃.symm))

/-- The raw next-page comparison retains the actual short-complex homology. -/
def nextPageHomologyNatIso (r : ℕ) (a n : ℤ) :
    spectralPageFunctor (K:=K) (r+1) a n ≅
      spectralPageShortFunctor r a n ⋙ ShortComplex.homologyFunctor (ModuleCat K) :=
  NatIso.ofComponents (fun C => C.weighted.nextPageHomologyIso r a n)
    (fun f => nextPageHomologyIso_natural f r a n)


theorem filteredQuasiIso_inverted_spectralHomology (t : ℕ) (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy
      (spectralPageShortFunctor (t+1) a n ⋙ ShortComplex.homologyFunctor (ModuleCat K)) := by
  intro C D f hf
  letI := filteredQuasiIso_inverted_spectralPageShort t a n f hf
  change IsIso ((ShortComplex.homologyFunctor (ModuleCat K)).map
    ((spectralPageShortFunctor (t+1) a n).map f))
  infer_instance

/-- Every vertex and backwards arrow of κ obeys the actual next-page dictionary. -/
theorem realized_nextPageHomology_square
    (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C D)
    (t : ℕ) (a n : ℤ) :
    (C.weighted.nextPageHomologyIso (t+1) a n).hom ≫
      b.realize (spectralPageShortFunctor (t+1) a n ⋙
        ShortComplex.homologyFunctor (ModuleCat K))
        (filteredQuasiIso_inverted_spectralHomology t a n) =
    b.realize (spectralPageFunctor ((t+1)+1) a n)
      (filteredQuasiIso_inverted_spectralPage (t+1) a n) ≫
        (D.weighted.nextPageHomologyIso (t+1) a n).hom := by
  exact b.realize_naturality (nextPageHomologyNatIso (t+1) a n).hom
    (filteredQuasiIso_inverted_spectralPage (t+1) a n)
    (filteredQuasiIso_inverted_spectralHomology t a n)

theorem realized_nextPageHomologyMap_square
    (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C D)
    (t : ℕ) (a n : ℤ) :
    (C.weighted.nextPageHomologyIso (t+1) a n).hom ≫
      ShortComplex.homologyMap
        (b.realize (spectralPageShortFunctor (t+1) a n)
          (filteredQuasiIso_inverted_spectralPageShort t a n)) =
    b.realize (spectralPageFunctor ((t+1)+1) a n)
      (filteredQuasiIso_inverted_spectralPage (t+1) a n) ≫
        (D.weighted.nextPageHomologyIso (t+1) a n).hom := by
  have h := realized_nextPageHomology_square b t a n
  rw [← b.realize_postcomp (spectralPageShortFunctor (t+1) a n)
    (filteredQuasiIso_inverted_spectralPageShort t a n)
    (ShortComplex.homologyFunctor (ModuleCat K))
    (filteredQuasiIso_inverted_spectralHomology t a n)] at h
  exact h
end CodexAIGC.MixedHodge.BoundedWeightedCochain