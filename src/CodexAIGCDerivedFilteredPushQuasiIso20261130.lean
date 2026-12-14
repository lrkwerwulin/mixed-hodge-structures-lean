import CodexAIGCNativeGodementBoundedQuasiIso20261130
import CodexAIGCDerivedFilteredPushGradedComparison20261130
import CodexAIGCNativeGodementDirectImageTermAcyclic20261130
import CodexAIGCNativeLeftExactAcyclicTerms20261130

/-!
# Quasi-isomorphisms for the specified bounded spatial Godement pushforward

The ordinary direct-image functor is applied only after the actual total
Godement resolution.  The total augmentation proves that the resolved
map is a quasi-isomorphism, and the actual Godement terms are proved
acyclic for that direct image.  The bounded acyclic-term theorem then
applies to the actual mapped arrow.

The associated-graded comparison is the canonical one obtained from the
original bounded weight-quotient diagram.  The concluding statement has
the exact hypotheses of the original deferred theorem and does not invoke
that deferred theorem.

This file is a compilation candidate until the scope check and selected
transitive axiom audit have succeeded.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

open NativeModuleSheaves NativeSheafFilteredComplexData NativeGodement

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

/-- The actual spatial Godement-derived map preserves a quasi-isomorphism
between the specified strictly bounded-below complexes. -/
theorem godementDerivedPush_map_quasiIso {K L : Complex R S}
    (hK : ∃ N : ℤ, K.IsStrictlyGE N) (hL : ∃ N : ℤ, L.IsStrictlyGE N)
    (u : K ⟶ L) [QuasiIso u] :
    QuasiIso ((godementDerivedPushFunctor R f).map u) := by
  let G := totalResolutionFunctor R S
  let P : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : P.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  letI : P.Additive := Functor.additive_of_preserves_binary_products _
  let GK : CochainComplex.Plus (ModuleSheaf R S) :=
    ⟨G.obj K, by
      obtain ⟨d, hd⟩ := hK
      letI := hd
      exact ⟨d, totalResolution_isStrictlyGE R S K d⟩⟩
  let resolvedTarget : CochainComplex.Plus (ModuleSheaf R S) :=
    ⟨G.obj L, by
      obtain ⟨d, hd⟩ := hL
      letI := hd
      exact ⟨d, totalResolution_isStrictlyGE R S L d⟩⟩
  let gu : GK ⟶ resolvedTarget := ObjectProperty.homMk (G.map u)
  letI : QuasiIso gu.hom := FilteredGodement.map_quasiIso R S hK hL u
  have hGK : ∀ i, LeftExactDerivedModel.AcyclicObject R S P (GK.obj.X i) := by
    intro i n
    obtain ⟨d, hd⟩ := hK
    letI := hd
    exact DirectImageTermAcyclicity.higherDirectImage_totalTerm_zero R f K d i n
  have hGL : ∀ i, LeftExactDerivedModel.AcyclicObject R S P (resolvedTarget.obj.X i) := by
    intro i n
    obtain ⟨d, hd⟩ := hL
    letI := hd
    exact DirectImageTermAcyclicity.higherDirectImage_totalTerm_zero R f L d i n
  letI : QuasiIso ((P.mapHomologicalComplex (.up ℤ)).map (G.map u)) :=
    LeftExactDerivedModel.map_quasiIso_of_acyclic_terms R S P gu hGK hGL
  let e := BoundedDirectImageExactness.directImageFunctorIso R f
  exact quasiIso_of_arrow_mk_iso
    ((P.mapHomologicalComplex (.up ℤ)).map (G.map u))
    ((godementDerivedPushFunctor R f).map u)
    (Arrow.isoMk' _ _ (e.app (G.obj K)) (e.app (G.obj L))
      (e.hom.naturality (G.map u)).symm)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush

open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

/-- The original specified filtered derived pushforward preserves
filtered quasi-isomorphisms, through its actual original graded maps. -/
theorem preservesFilteredQuasiIso_proved {C D : BoundedFiltered R S}
    (u : C ⟶ D) (hu : FilteredQuasiIso R S u) :
    FilteredQuasiIso R T ((functor R f).map u) := by
  intro a
  change QuasiIso ((map R f u).gradedMap a)
  letI : QuasiIso (u.gradedMap a) := hu a
  letI : QuasiIso ((godementDerivedPushFunctor R f).map (u.gradedMap a)) :=
    godementDerivedPush_map_quasiIso R f (boundedWeightGrade C a).boundedBelow
      (boundedWeightGrade D a).boundedBelow (u.gradedMap a)
  exact quasiIso_of_arrow_mk_iso
    ((godementDerivedPushFunctor R f).map (u.gradedMap a))
    ((map R f u).gradedMap a)
    (Arrow.isoMk' _ _ (gradedIso R f C a) (gradedIso R f D a)
      (gradedIso_naturality R f u a)).symm

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush
