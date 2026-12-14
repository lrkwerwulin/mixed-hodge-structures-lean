import CodexAIGCPetersSteenbrinkCh04Sec03CohomologyCore
import CodexAIGCNativeSheafPlusCoefficientAdjunction

/-! Normalize the original weighted comparison zigzag after forgetting
weights, using the specified chain maps of its chosen arrows. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.HodgeDeRhamUnderlyingRealization
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.Comparison
open MixedHodge.PetersSteenbrink.Ch04
universe u v u₁ v₁ u₂ v₂

private theorem mapped_identity_tail {C : Type u₁} [Category.{v₁} C]
    {A : Type u₂} [Category.{v₂} A] (H : C ⥤ A) {W X Y Z : C}
    (a : H.obj W ⟶ H.obj X) (b : H.obj X ⟶ H.obj Y) (c : H.obj Y ⟶ H.obj Z) :
    a ≫ b ≫ c ≫ H.map (𝟙 Z) = a ≫ b ≫ c := by
  rw [H.map_id, Category.comp_id]

theorem restriction_map {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    {T : TopCat.{0}} {C E : BoundedFiltered S T} (g : C ⟶ E) :
    (forgetWeightedPlusFunctor (R := R) (T := T)).map
      ((MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor σ).map g) =
    ObjectProperty.homMk ((restrictComplex T σ).map g.chainMap) := by
  apply ObjectProperty.hom_ext
  exact (Classical.choose_spec (exists_restrictWeightedMap σ g)).1

theorem canonical_map {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    {T : TopCat.{0}} {C E : CochainComplex.Plus (ModuleSheaf S T)} (g : C ⟶ E) :
    (forgetWeightedPlusFunctor (R := R) (T := T)).map
      ((restrictWeightedFunctor σ).map (canonicalFilteredMap g)) =
    (restrictPlusFunctor T σ).map g := by
  rw [restriction_map]
  apply ObjectProperty.hom_ext
  exact congrArg (restrictComplex T σ).map
    (Classical.choose_spec (exists_canonicalFilteredMap g)).1

theorem inverts_restricted_map {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    {T : TopCat.{0}} {C E : CochainComplex.Plus (ModuleSheaf S T)}
    {A : Type u} [Category.{v} A]
    (H : CochainComplex.Plus (ModuleSheaf R T) ⥤ A)
    (hH : (CochainComplex.Plus.quasiIso (ModuleSheaf R T)).IsInvertedBy H)
    (g : C ⟶ E) (hg : QuasiIso g.hom) :
    IsIso (H.map ((restrictPlusFunctor T σ).map g)) := by
  let F := forgetWeightedPlusFunctor (R := R) (T := T)
  let w := (MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor σ).map (canonicalFilteredMap g)
  have hw : FilteredQuasiIso R T w :=
    restrictWeightedFunctor_quasiIso σ (canonicalFilteredMap g) (canonicalFilteredMap_quasiIso g hg)
  have hq : (CochainComplex.Plus.quasiIso (ModuleSheaf R T)) (F.map w) := by
    change QuasiIso (F.map w).hom
    exact forgetWeightedPlusFunctor_quasiIso w hw
  have hi := hH (F.map w) hq
  dsimp only [F, w] at hi
  rw [canonical_map] at hi
  exact hi

theorem coefficient_first {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (σ : R →+* ℂ) :
    (hodgeDeRhamBetaUnderlying D σ).first =
      ObjectProperty.homMk (godementCoefficient D σ) := by
  apply ObjectProperty.hom_ext
  change (canonicalCoefficientWeighted D σ).chainMap = godementCoefficient D σ
  exact (Classical.choose_spec (exists_canonicalCoefficientWeighted D σ)).1

theorem tau_map {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (σ : R →+* ℂ) :
    (forgetWeightedPlusFunctor (R := R) (T := X.space)).map
      ((restrictWeightedFunctor σ).map (tauToWeight D)) =
    𝟙 (restrictPlus X.space σ (logarithmicPlus D)) := by
  rw [restriction_map]
  apply ObjectProperty.hom_ext
  change (restrictComplex X.space σ).map (tauToWeight D).chainMap = 𝟙 _
  exact (congrArg (restrictComplex X.space σ).map
    (Classical.choose_spec (exists_tauToWeight D)).1).trans
      ((restrictComplex X.space σ).map_id _)

theorem tail_factor {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (σ : R →+* ℂ)
    {A : Type u} [Category.{v} A]
    (H : CochainComplex.Plus (ModuleSheaf R X.space) ⥤ A)
    (hH : (CochainComplex.Plus.quasiIso (ModuleSheaf R X.space)).IsInvertedBy H) :
    (hodgeDeRhamBetaUnderlying D σ).realize H hH ≫
        H.map ((restrictPlusFunctor X.space σ).map (logToPunctured D)) ≫
        H.map ((restrictPlusFunctor X.space σ).map (puncturedToDerivedOpen D)) =
      H.map (ObjectProperty.homMk (godementCoefficient D σ)) ≫
        H.map ((restrictPlusFunctor X.space σ).map (godementToDerivedOpen D)) := by
  haveI : IsIso (H.map ((restrictPlusFunctor X.space σ).map (puncturedToDerivedOpen D))) :=
    inverts_restricted_map σ H hH (puncturedToDerivedOpen D) (puncturedToDerivedOpen_quasiIso D)
  haveI : IsIso (H.map ((restrictPlusFunctor X.space σ).map (logToPunctured D))) :=
    inverts_restricted_map σ H hH (logToPunctured D) (proposition_4_3_inclusion D)
  have he : (hodgeDeRhamBetaUnderlying D σ).realize H hH =
      H.map (ObjectProperty.homMk (godementCoefficient D σ)) ≫
        H.map ((restrictPlusFunctor X.space σ).map (godementToDerivedOpen D)) ≫
        inv (H.map ((restrictPlusFunctor X.space σ).map (puncturedToDerivedOpen D))) ≫
        inv (H.map ((restrictPlusFunctor X.space σ).map (logToPunctured D))) := by
    unfold PseudoMorphism.realize
    rw [coefficient_first]
    congr 1
    simp only [hodgeDeRhamBetaUnderlying, hodgeDeRhamBeta, PseudoMorphism.map,
      Chain.map, Chain.toIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
      Iso.refl_hom, canonical_map, tau_map, Category.comp_id]
    exact mapped_identity_tail H _ _ _
  rw [he]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]

end CodexAIGC.HodgeDeRhamUnderlyingRealization

#print axioms CodexAIGC.HodgeDeRhamUnderlyingRealization.restriction_map
#print axioms CodexAIGC.HodgeDeRhamUnderlyingRealization.canonical_map
#print axioms CodexAIGC.HodgeDeRhamUnderlyingRealization.inverts_restricted_map
#print axioms CodexAIGC.HodgeDeRhamUnderlyingRealization.coefficient_first
#print axioms CodexAIGC.HodgeDeRhamUnderlyingRealization.tau_map
#print axioms CodexAIGC.HodgeDeRhamUnderlyingRealization.tail_factor
