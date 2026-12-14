import CodexAIGCSourceLinearCoefficientComparisons

/-! Naturality of the genuine extension/restriction augmentation counit.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {R S : Type u} [CommRing R] [CommRing S]

theorem coefficientCounit_naturality (f : R →+* S)
    {X Y : BoundedCochain (ModuleCat.{u} S)} (g : X ⟶ Y) :
    (extendBoundedCochain f).map ((restrictBoundedCochain f).map g) ≫
      coefficientCounit f Y = coefficientCounit f X ≫ g := by
  apply HomologicalComplex.hom_ext
  intro n
  change (ModuleCat.extendScalars f).map
      ((ModuleCat.restrictScalars f).map (g.f n)) ≫
        ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm (𝟙 _) =
      ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm (𝟙 _) ≫ g.f n
  simp only [Adjunction.homEquiv_symm_id]
  exact (ModuleCat.extendRestrictScalarsAdj f).counit.naturality (g.f n)
end CodexAIGC.MixedHodge.Comparison