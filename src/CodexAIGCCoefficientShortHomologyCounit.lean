import CodexAIGCCanonicalShortHomologyComposition
import CodexAIGCGenericSpectralAugmentedShortComplex
import CodexAIGCCoefficientCounitNaturality

/-! Prepared, unverified true scalar counit/homology square for actual
short complexes. In particular it applies to spectral page short complexes;
the counit is an arbitrary actual map, with no invertibility assumption. -/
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
private theorem shortHomologyIdentity_hom {C : Type*} [Category C] [Abelian C]
    (T : ShortComplex C) : (T.mapHomologyIso (𝟭 C)).hom = 𝟙 T.homology := by
  let h := T.homologyData.left
  rw [h.mapHomologyIso_eq (𝟭 C)]
  have hd : h.map (𝟭 C) = h := by
    apply leftHomologyData_ext <;> rfl
  have hh : (h.map (𝟭 C)).homologyIso.hom = h.homologyIso.hom := by congr 2
  change (h.map (𝟭 C)).homologyIso.hom ≫ h.homologyIso.inv = 𝟙 _
  rw [hh]
  exact h.homologyIso.hom_inv_id

private theorem shortHomologyIdentity_inv {C : Type*} [Category C] [Abelian C]
    (T : ShortComplex C) : (T.mapHomologyIso (𝟭 C)).inv = 𝟙 T.homology := by
  let e : T.homology ≅ T.homology := T.mapHomologyIso (𝟭 C)
  have he : e.hom = 𝟙 _ := shortHomologyIdentity_hom T
  have hc := e.inv_hom_id
  rw [he,Category.comp_id] at hc
  exact hc

theorem coefficientShortCounit_homology {K S : Type} [Field K] [Field S]
    (f : K →+* S) (hf : f.Flat) (T : ShortComplex (ModuleCat S)) :
    letI := extendScalars_preservesHomology f hf
    ShortComplex.homologyMap (BoundedWeightedCochain.coefficientSpectralShortCounit f T) =
      ((T.map (ModuleCat.restrictScalars f)).mapHomologyIso (ModuleCat.extendScalars f)).hom ≫
      (ModuleCat.extendScalars f).map (T.mapHomologyIso (ModuleCat.restrictScalars f)).hom ≫
      (ModuleCat.extendRestrictScalarsAdj f).counit.app T.homology := by
  letI := extendScalars_preservesHomology f hf
  have hmap : BoundedWeightedCochain.coefficientSpectralShortCounit f T =
      T.mapNatTrans (ModuleCat.extendRestrictScalarsAdj f).counit := by
    ext1 <;> rfl
  have hn := ShortComplex.homologyMap_mapNatTrans T (ModuleCat.extendRestrictScalarsAdj f).counit
  rw [← hmap,shortHomologyIdentity_inv] at hn
  have hn' : ShortComplex.homologyMap (BoundedWeightedCochain.coefficientSpectralShortCounit f T) =
      (T.mapHomologyIso (ModuleCat.restrictScalars f ⋙ ModuleCat.extendScalars f)).hom ≫
        (ModuleCat.extendRestrictScalarsAdj f).counit.app T.homology :=
    hn.trans (congrArg (fun q =>
      (T.mapHomologyIso (ModuleCat.restrictScalars f ⋙ ModuleCat.extendScalars f)).hom ≫ q)
      (Category.comp_id ((ModuleCat.extendRestrictScalarsAdj f).counit.app T.homology)))
  exact hn'.trans (congrArg (fun q => q ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app T.homology)
    (shortHomologyIso_composite_hom (ModuleCat.restrictScalars f) (ModuleCat.extendScalars f) T).symm)

end CodexAIGC.MixedHodge