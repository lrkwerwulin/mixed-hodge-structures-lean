import CodexAIGCPuncturedFormRestriction
import CodexAIGCOpenAugmentationFactor
import CodexAIGCHolomorphicResolution

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex

namespace CodexAIGC.OpenHolomorphicResolution
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem component (p : ℕ) :
    (ordinaryToLog D ≫ logInclusion D).f (p : ℤ) =
      ((holomorphicDeRhamNat X).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
        PuncturedFormRestriction.sheafMap D p ≫
          ((puncturedDeRhamNat D).extendXIso ComplexShape.embeddingUpNat rfl).inv := by
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  rw [comp_f]
  unfold ordinaryToLog logInclusion
  change (extendMap _ ComplexShape.embeddingUpNat).f (p : ℤ) ≫
    (extendMap (logInclusionNat D) ComplexShape.embeddingUpNat).f (p : ℤ) = _
  rw [extendMap_f _ _ (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl),
    extendMap_f _ _ (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, logInclusionNat,
    PuncturedFormRestriction.sheafMap]
  rw [← Category.assoc (F.map _), ← F.map_comp]
  congr 1

theorem restricted_comparison :
    IsIso (inverseImageComplexMap ℂ D.inclusion (ordinaryToLog D ≫ logInclusion D)) := by
  let F := TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion
  let g := inverseImageComplexMap ℂ D.inclusion (ordinaryToLog D ≫ logInclusion D)
  letI (i : ℤ) : IsIso (g.f i) := by
    by_cases hi : 0 ≤ i
    · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      change IsIso (F.map ((ordinaryToLog D ≫ logInclusion D).f (p : ℤ)))
      rw [component D p, Functor.map_comp, Functor.map_comp]
      letI : IsIso (F.map (PuncturedFormRestriction.sheafMap D p)) :=
        PuncturedFormRestriction.restricted_isIso D p
      infer_instance
    · have no_degree (p : ℕ) : ComplexShape.embeddingUpNat.f p ≠ i := by
        change (p : ℤ) ≠ i
        omega
      have hA := (holomorphicDeRhamNat X).isZero_extend_X ComplexShape.embeddingUpNat i no_degree
      have hB := (puncturedDeRhamNat D).isZero_extend_X ComplexShape.embeddingUpNat i no_degree
      exact isIso_of_source_target_iso_zero (g.f i) (F.map_isZero hA).isoZero (F.map_isZero hB).isoZero
  exact HomologicalComplex.Hom.isIso_of_components g

theorem quasiIso : QuasiIso (openConstantAugmentation D) :=
  OpenAugmentationFactor.quasiIso_of_restricted_comparison D
    (HolomorphicResolution.quasiIso X) (restricted_comparison D)

end CodexAIGC.OpenHolomorphicResolution

#print axioms CodexAIGC.OpenHolomorphicResolution.quasiIso
