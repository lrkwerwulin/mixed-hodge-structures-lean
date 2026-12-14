import CodexAIGCCanonicalCohomologyComposition
import CodexAIGCCoefficientCounitNaturality

/-! Prepared, unverified actual scalar-counit/cohomology coherence.
Flatness is used solely to obtain the genuine exact extension functor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison

private theorem leftHomologyData_ext {A : Type*} [Category A]
    [Limits.HasZeroMorphisms A] {S : ShortComplex A}
    (h₁ h₂ : S.LeftHomologyData) (hK : h₁.K = h₂.K) (hH : h₁.H = h₂.H)
    (hi : HEq h₁.i h₂.i) (hπ : HEq h₁.π h₂.π) : h₁ = h₂ := by
  rcases h₁ with ⟨K₁,H₁,i₁,π₁,w₁,l₁,v₁,c₁⟩
  rcases h₂ with ⟨K₂,H₂,i₂,π₂,w₂,l₂,v₂,c₂⟩
  dsimp only at hK hH hi hπ
  cases hK
  cases hH
  cases hi
  cases hπ
  have hl : l₁ = l₂ := Subsingleton.elim _ _
  cases hl
  have hc : c₁ = c₂ := Subsingleton.elim _ _
  cases hc
  rfl
private theorem cohomologyIdentity_hom {C : Type*} [Category C] [Abelian C]
    (H : CochainComplex C ℤ) (n : ℤ) :
    (mappedCohomologyIso (𝟭 C) H n).hom = 𝟙 (H.homology n) := by
  let S := H.sc n
  let h := S.homologyData.left
  change (S.mapHomologyIso (𝟭 C)).hom=𝟙 _
  rw [h.mapHomologyIso_eq (𝟭 C)]
  have hd : h.map (𝟭 C) = h := by
    apply leftHomologyData_ext <;> rfl
  have hh : (h.map (𝟭 C)).homologyIso.hom = h.homologyIso.hom := by congr 2
  change (h.map (𝟭 C)).homologyIso.hom ≫ h.homologyIso.inv = 𝟙 _
  rw [hh]
  exact h.homologyIso.hom_inv_id

private theorem cohomologyIdentity_inv {C : Type*} [Category C] [Abelian C]
    (H : CochainComplex C ℤ) (n : ℤ) :
    (mappedCohomologyIso (𝟭 C) H n).inv = 𝟙 (H.homology n) := by
  let e : H.homology n ≅ H.homology n := mappedCohomologyIso (𝟭 C) H n
  have he : e.hom = 𝟙 _ := cohomologyIdentity_hom H n
  have hc := e.inv_hom_id
  rw [he,Category.comp_id] at hc
  exact hc

/-- Cohomology of the whole-complex scalar counit is the actual module
counit on cohomology through the canonical restriction/extension comparisons. -/
theorem coefficientCounit_cohomology {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) (Y : BoundedCochain (ModuleCat S)) (n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    HomologicalComplex.homologyMap (coefficientCounit f Y) n =
      (mappedCohomologyIso (ModuleCat.extendScalars f)
        ((restrictBoundedCochain f).obj Y).complex n).hom ≫
      (ModuleCat.extendScalars f).map
        (mappedCohomologyIso (ModuleCat.restrictScalars f) Y.complex n).hom ≫
      (ModuleCat.extendRestrictScalarsAdj f).counit.app (Y.complex.homology n) := by
  letI := extendScalars_preservesHomology f hf
  have hcounit : coefficientCounit f Y =
      ((ModuleCat.extendRestrictScalarsAdj f).counit.mapHomologicalComplex (ComplexShape.up ℤ)).app Y.complex := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (ModuleCat.extendRestrictScalarsAdj f).homEquiv_symm_id (Y.complex.X i)
  have hn := mappedCohomologyIso_natTrans (ComplexShape.up ℤ)
    (ModuleCat.extendRestrictScalarsAdj f).counit Y.complex n
  rw [← hcounit] at hn
  change HomologicalComplex.homologyMap (coefficientCounit f Y) n =
      (mappedCohomologyIso (ModuleCat.restrictScalars f ⋙ ModuleCat.extendScalars f)
        Y.complex n).hom ≫ (ModuleCat.extendRestrictScalarsAdj f).counit.app
        (Y.complex.homology n) ≫ (mappedCohomologyIso (𝟭 (ModuleCat S)) Y.complex n).inv at hn
  rw [cohomologyIdentity_inv] at hn
  have hn' : HomologicalComplex.homologyMap (coefficientCounit f Y) n =
      (mappedCohomologyIso (ModuleCat.restrictScalars f ⋙ ModuleCat.extendScalars f) Y.complex n).hom ≫
        (ModuleCat.extendRestrictScalarsAdj f).counit.app (Y.complex.homology n) :=
    hn.trans (congrArg (fun q =>
      (mappedCohomologyIso (ModuleCat.restrictScalars f ⋙ ModuleCat.extendScalars f) Y.complex n).hom ≫ q)
      (Category.comp_id ((ModuleCat.extendRestrictScalarsAdj f).counit.app (Y.complex.homology n))))
  exact hn'.trans (congrArg (fun g => g ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app (Y.complex.homology n))
    (mappedCohomologyIso_composite_hom (ModuleCat.restrictScalars f)
      (ModuleCat.extendScalars f) Y.complex n).symm)
end CodexAIGC.MixedHodge
