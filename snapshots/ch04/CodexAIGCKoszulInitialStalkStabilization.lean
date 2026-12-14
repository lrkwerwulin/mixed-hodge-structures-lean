import CodexAIGCKoszulBottomStalkStabilization
import CodexAIGCKoszulInitialStabilization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped ZeroObject

namespace CodexAIGC.KoszulInitialStalkStabilization

open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev point (x : X.space) :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℚ) X.space ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x

private theorem point_additive (x : X.space) : (point (X := X) x).Additive := by
  dsimp only [point]
  infer_instance

attribute [local instance] point_additive

private abbrev complex (p : ℕ) (x : X.space) :=
  ((point (X := X) x).mapHomologicalComplex (.up ℕ)).obj (koszulModel D p).complex

private theorem aboveTerm (x : X.space) : IsZero ((complex D 0 x).X 1) :=
  (point (X := X) x).map_isZero ((koszulModel D 0).above 1 (by omega))

def linearMap (x : X.space) :
    (complex D 0 x).sc' 0 0 1 ⟶
      KoszulInitialStabilization.shortComplex
        (M := (koszulHolomorphicRational X).stalk x)
        (N := (koszulDivisorialRational D).stalk x) where
  τ₁ := 0
  τ₂ := (KoszulStalkDifferential.termStalk D 0 0 0 (by omega) (by omega) x).hom
  τ₃ := 0
  comm₁₂ := by
    change 0 ≫ _ = (complex D 0 x).d 0 0 ≫ _
    simp
  comm₂₃ := by simp [KoszulInitialStabilization.shortComplex]

theorem linearMap_homology_isIso (x : X.space) :
    IsIso (ShortComplex.homologyMap (linearMap D x)) := by
  let α := linearMap D x
  letI : IsIso α.τ₂ := by dsimp [α, linearMap]; infer_instance
  letI : IsIso α.τ₃ := isIso_of_source_target_iso_zero _ (aboveTerm D x).isoZero (Iso.refl _)
  letI : Epi α.τ₁ := epi_of_target_iso_zero _ (Iso.refl _)
  exact ShortComplex.isIso_homologyMap_of_isIso_cyclesMap_of_epi
    (inferInstance : IsIso (ShortComplex.cyclesMap α)) inferInstance

theorem transition_comm (x : X.space) :
    KoszulBottomStalkStabilization.transition D 0 x ≫
        KoszulBottomStalkStabilization.linearMap D 0 x =
      linearMap D x ≫ KoszulInitialStabilization.transition
        (KoszulRationalExponential.stalk D x).hom (KoszulKernelOneStalk.one D x) := by
  apply ShortComplex.hom_ext
  · exact (isZero_zero (ModuleCat ℚ)).eq_of_tgt _ _
  · exact KoszulStalkTransition.transition D 0 0 (by omega) x
  · exact (aboveTerm D x).eq_of_src _ _

/-- The chosen initial transition stabilizes degree zero. Its proof uses
the empty tensor and the actual kernel-one coefficient, including the
separate exponent-zero-to-one boundary. -/
theorem homology_isIso (x : X.space) :
    IsIso (ShortComplex.homologyMap (KoszulBottomStalkStabilization.transition D 0 x)) := by
  let α := linearMap D x
  let β := KoszulBottomStalkStabilization.linearMap D 0 x
  let t := KoszulInitialStabilization.transition
    (KoszulRationalExponential.stalk D x).hom (KoszulKernelOneStalk.one D x)
  letI : IsIso (ShortComplex.homologyMap α) := linearMap_homology_isIso D x
  letI : IsIso (ShortComplex.homologyMap β) :=
    KoszulBottomStalkStabilization.linearMap_homology_isIso D 0 x
  obtain ⟨basis, hb⟩ := KoszulKernelOneStalk.exists_normalized_basis D x
  letI : IsIso (ShortComplex.homologyMap t) :=
    KoszulInitialStabilization.homology_isIso _ _ basis hb
  have h : ShortComplex.homologyMap (KoszulBottomStalkStabilization.transition D 0 x) =
      ShortComplex.homologyMap α ≫ ShortComplex.homologyMap t ≫
        inv (ShortComplex.homologyMap β) := by
    apply (cancel_mono (ShortComplex.homologyMap β)).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    simpa only [ShortComplex.homologyMap_comp] using
      congrArg (fun f => ShortComplex.homologyMap f) (transition_comm D x)
  rw [h]
  infer_instance

end CodexAIGC.KoszulInitialStalkStabilization

#print axioms CodexAIGC.KoszulInitialStalkStabilization.linearMap_homology_isIso
#print axioms CodexAIGC.KoszulInitialStalkStabilization.transition_comm
#print axioms CodexAIGC.KoszulInitialStalkStabilization.homology_isIso
