import CodexAIGCGenericSpectralRestriction
import CodexAIGCGenericEOneComparisonDifferential

/-! Prepared, unverified actual augmented E1 comparison differential square.
The genuine weighted zigzag is realized, then its native scalar-restriction
page dictionary and the actual extension/restriction counit are used.
No differential square, scalar compatibility, or total MHS is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

def restrictedPageHom (a n : ℤ) :
    ModuleCat.of K ((restrict f D).weighted.SpectralPage 1 a n) ⟶
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (D.weighted.SpectralPage 1 a n)) :=
  (ModuleCat.homAddEquiv
    (M:=ModuleCat.of K ((restrict f D).weighted.SpectralPage 1 a n))
    (N:=(ModuleCat.restrictScalars f).obj (ModuleCat.of S (D.weighted.SpectralPage 1 a n)))).symm
      (restrictedPageEquiv f D 1 a n).toLinearMap

def restrictedEOneComparison (a n : ℤ) :
    ModuleCat.of K (C.weighted.SpectralPage 1 a n) ⟶
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (D.weighted.SpectralPage 1 a n)) :=
  b.realize (eOneFunctor a n) (filteredQuasiIso_inverted_eOne a n) ≫
    restrictedPageHom f (D:=D) a n

theorem restrictedEOneComparison_differential (a n : ℤ) :
    ModuleCat.ofHom (C.weighted.spectralDifferential 1 a n) ≫
      restrictedEOneComparison f b (a-1) (n+1) =
    restrictedEOneComparison f b a n ≫
      (ModuleCat.restrictScalars f).map (ModuleCat.ofHom (D.weighted.spectralDifferential 1 a n)) := by
  have h1 := eOneComparison_differential b a n
  have h2 : ModuleCat.ofHom ((restrict f D).weighted.spectralDifferential 1 a n) ≫
      restrictedPageHom f (D:=D) (a-1) (n+1) =
    restrictedPageHom f (D:=D) a n ≫
      (ModuleCat.restrictScalars f).map (ModuleCat.ofHom (D.weighted.spectralDifferential 1 a n)) :=
    restrictedPage_differential f D 1 a n
  have h1' := congrArg (fun t => t ≫ restrictedPageHom f (D:=D) (a-1) (n+1)) h1
  simp only [Category.assoc] at h1'
  have h2' := congrArg (fun t => b.realize (eOneFunctor a n)
    (filteredQuasiIso_inverted_eOne a n) ≫ t) h2
  exact h1'.trans h2'

/-- Actual scalar-augmented E1 arrow, built from κ data and the true counit. -/
def augmentedEOneComparison (a n : ℤ) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of K (C.weighted.SpectralPage 1 a n)) ⟶
      ModuleCat.of S (D.weighted.SpectralPage 1 a n) :=
  (ModuleCat.extendScalars f).map (restrictedEOneComparison f b a n) ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app _

/-- Genuine d1 square after scalar augmentation, derived from raw κ. -/
theorem augmentedEOneComparison_differential (a n : ℤ) :
    (ModuleCat.extendScalars f).map (ModuleCat.ofHom (C.weighted.spectralDifferential 1 a n)) ≫
      augmentedEOneComparison f b (a-1) (n+1) =
    augmentedEOneComparison f b a n ≫
      ModuleCat.ofHom (D.weighted.spectralDifferential 1 a n) := by
  let F := ModuleCat.extendScalars f
  have h := congrArg (fun g => F.map g)
    (restrictedEOneComparison_differential f b a n)
  simp only [Functor.map_comp] at h
  have hc := (ModuleCat.extendRestrictScalarsAdj f).counit.naturality
    (ModuleCat.ofHom (D.weighted.spectralDifferential 1 a n))
  have h' := congrArg (fun t => t ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app
      (ModuleCat.of S (D.weighted.SpectralPage 1 (a-1) (n+1)))) h
  simp only [Category.assoc] at h'
  have hc' := congrArg (fun t => F.map (restrictedEOneComparison f b a n) ≫ t) hc
  simp only [Functor.comp_map,Functor.id_map] at hc'
  exact h'.trans hc'
end CodexAIGC.MixedHodge.BoundedWeightedCochain
