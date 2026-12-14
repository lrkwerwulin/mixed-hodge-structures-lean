import CodexAIGCNativeGodementSourceLinearComparison
import CodexAIGCNativeGodementSourceLinearWeightedComparison
import CodexAIGCComparisonRetargetIso

/-! Godement comparison maps with the scalar-restriction isomorphism
absorbed into the last arrow. Their shape equals the input shape. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison NativeModuleSheaves

namespace NativeSheafCoefficients
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (σ : R →+* S)

local instance : (BoundedCochain.quasiIso (ModuleCat R)).RespectsIso := by
  change ((HomologicalComplex.quasiIso (ModuleCat R) (.up ℤ)).inverseImage
    (BoundedCochain.forget (ModuleCat R))).RespectsIso
  infer_instance

def SourceLinearSheafComparison.godementSectionsSameShape
    {C : CochainComplex.Plus (ModuleSheaf R X)} {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X σ C D) :
    SourceLinearCoefficientPseudoMorphism σ
      ((nativeGodementSectionsBoundedFunctor R X).obj C)
      ((nativeGodementSectionsBoundedFunctor S X).obj D) :=
  (p.map (nativeGodementSectionsBoundedFunctor R X)
    (nativeGodementSectionsBoundedFunctor_quasiIso R X)).retargetIso
      (godementSectionsRestrictionBoundedIso X σ D)

@[simp] theorem SourceLinearSheafComparison.godementSectionsSameShape_shape
    {C : CochainComplex.Plus (ModuleSheaf R X)} {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X σ C D) :
    (p.godementSectionsSameShape X σ).shape = p.shape := by
  simp only [godementSectionsSameShape, PseudoMorphism.retargetIso_shape]
  rfl

end NativeSheafCoefficients
namespace NativeSheafFilteredComplexData
variable {K S : Type} [Field K] [Field S] {X : TopCat} (σ : K →+* S)

local instance : (BoundedWeightedCochain.filteredQuasiIso (K := K)).RespectsIso := by
  refine MorphismProperty.RespectsIso.mk _ ?_ ?_
  · intro A B C e f hf a
    let F := BoundedWeightedCochain.gradedFunctor a ⋙ BoundedCochain.forget (ModuleCat K)
    change QuasiIso (F.map (e.hom ≫ f))
    rw [Functor.map_comp]
    letI : QuasiIso (F.map f) := hf a
    infer_instance
  · intro A B C e f hf a
    let F := BoundedWeightedCochain.gradedFunctor a ⋙ BoundedCochain.forget (ModuleCat K)
    change QuasiIso (F.map (f ≫ e.hom))
    rw [Functor.map_comp]
    letI : QuasiIso (F.map f) := hf a
    infer_instance

def SourceLinearWeightedSheafComparison.godementWeightedSectionsSameShape
    {C : BoundedFiltered K X} {D : BoundedFiltered S X}
    (p : SourceLinearWeightedSheafComparison σ C D) :
    PseudoMorphism (fun {_ _} g => BoundedWeightedCochain.filteredQuasiIso g)
      C.godementSectionsWeighted (BoundedWeightedCochain.restrict σ D.godementSectionsWeighted) :=
  p.godementWeightedMap.retargetIso (D.godementWeightedRestrictionIso σ).symm

@[simp] theorem SourceLinearWeightedSheafComparison.godementWeightedSectionsSameShape_shape
    {C : BoundedFiltered K X} {D : BoundedFiltered S X}
    (p : SourceLinearWeightedSheafComparison σ C D) :
    (p.godementWeightedSectionsSameShape σ).shape = p.shape := by
  simp only [godementWeightedSectionsSameShape, PseudoMorphism.retargetIso_shape]
  rfl

end NativeSheafFilteredComplexData
end CodexAIGC.MixedHodge
