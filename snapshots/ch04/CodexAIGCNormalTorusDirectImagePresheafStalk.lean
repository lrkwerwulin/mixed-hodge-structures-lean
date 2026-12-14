import CodexAIGCSNCNormalTorusNeighborhoodMaps
import CodexAIGCCompatibleNeighborhoodStalk
import CodexAIGCRingOrdinaryPullbackComparison

/-! The stalk of the actual local direct-image cohomology presheaf is the
ordinary cohomology of the branch-labeled normal torus. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite HomologicalComplex

namespace CodexAIGC.SNCNormalTorusOrdinaryCohomology

open MixedHodge.PetersSteenbrink.Ch04 PuncturedPolydiskNormalHomotopy
open MixedHodge.ContinuousSingular MixedHodge.RingContinuousSingular
open AnalyticManifoldLocalTopology

variable (R : Type) [CommRing R]
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) {x : X.space}
variable (c : AdaptedChart D.component x)

private theorem neighborhoodOrdinaryPullback_isIso (U : Neighborhood D c) (n : ℕ) :
    IsIso (ordinaryContinuousPullback R (TopCat.ofHom (neighborhoodAngle D c U).toFun) (n : ℤ)) := by
  let P := Opens.comap D.inclusion.hom U.val.val
  let T := NormalTorus (activeComponents D x)
  let θ := neighborhoodAngle D c U
  let f : TopCat.of P ⟶ TopCat.of T := TopCat.ofHom θ.toFun
  letI := analytic_metrizable X
  letI := analytic_stronglyLocallyContractible X
  letI := D.openComplement.isOpen.stronglyLocallyContractibleSpace
  letI := P.isOpen.stronglyLocallyContractibleSpace
  letI := normal_metrizable (activeComponents D x)
  let hP : LocallyContractibleSpace P := StronglyLocallyContractibleSpace.locallyContractible
  let hT : LocallyContractibleSpace T := normal_locallyContractible (activeComponents D x)
  let a := continuousCohomologyIsoOrdinary R hP n
  let b := continuousCohomologyIsoOrdinary R hT n
  let e := (continuousCochainHomotopyEquiv R θ).toHomologyIso n
  have h : b.hom ≫ ordinaryContinuousPullback R f (n : ℤ) = e.hom ≫ a.hom :=
    continuousCohomologyIsoOrdinary_pullback R f hP hT n
  have he : (b.symm ≪≫ e ≪≫ a).hom = ordinaryContinuousPullback R f (n : ℤ) := by
    apply (cancel_epi b.hom).mp
    change b.hom ≫ b.inv ≫ e.hom ≫ a.hom = _
    rw [b.hom_inv_id_assoc, h]
  change IsIso (ordinaryContinuousPullback R f (n : ℤ))
  rw [← he]
  infer_instance

def neighborhoodOrdinaryIso (U : Neighborhood D c) (n : ℕ) :
    ordinaryCohomology R (TopCat.of (NormalTorus (activeComponents D x))) (n : ℤ) ≅
      (localDirectImageCohomologyPresheaf R D.inclusion (n : ℤ)).obj (op U.val.val) := by
  letI := neighborhoodOrdinaryPullback_isIso R D c U n
  exact asIso (ordinaryContinuousPullback R (TopCat.ofHom (neighborhoodAngle D c U).toFun) (n : ℤ))

theorem neighborhoodOrdinaryIso_naturality {U V : Neighborhood D c} (h : U ≤ V) (n : ℕ) :
    (neighborhoodOrdinaryIso R D c V n).hom ≫
      (localDirectImageCohomologyPresheaf R D.inclusion (n : ℤ)).map
        (homOfLE (show U.val.val ≤ V.val.val from h)).op =
    (neighborhoodOrdinaryIso R D c U n).hom := by
  change ordinaryContinuousPullback R (TopCat.ofHom (neighborhoodAngle D c V).toFun) (n : ℤ) ≫
      ordinaryContinuousPullback R
        (openInclusion (T := TopCat.of D.openComplement)
          (V := Opens.comap D.inclusion.hom U.val.val)
          (W := Opens.comap D.inclusion.hom V.val.val)
          (fun _ hz => (show U.val.val ≤ V.val.val from h) hz)) (n : ℤ) =
      ordinaryContinuousPullback R (TopCat.ofHom (neighborhoodAngle D c U).toFun) (n : ℤ)
  rw [← ordinaryContinuousPullback_comp, neighborhoodAngle_restrict D c h]

/-- The isomorphism is given by taking the germ of the actual angular
pullback on any chart neighborhood in the basis. -/
theorem directImagePresheafStalk (n : ℕ) :
    ∃ e : ordinaryCohomology R (TopCat.of (NormalTorus (activeComponents D x))) (n : ℤ) ≅
        (localDirectImageCohomologyPresheaf R D.inclusion (n : ℤ)).stalk x,
      ∀ U : Neighborhood D c, e.hom =
        (neighborhoodOrdinaryIso R D c U n).hom ≫
          (localDirectImageCohomologyPresheaf R D.inclusion (n : ℤ)).germ U.val.val x U.val.property := by
  letI : Nonempty (Neighborhood D c) :=
    ⟨Classical.choose (neighborhood_cofinal D c ⊤ trivial)⟩
  have common (U V : Neighborhood D c) : ∃ W ≤ U, W ≤ V :=
    neighborhood_smaller D c U V.val.val V.val.property
  exact CompatibleNeighborhoodStalk.exists_iso
    (localDirectImageCohomologyPresheaf R D.inclusion (n : ℤ)) x
    (fun U : Neighborhood D c => U.val.val) (fun U => U.val.property) (fun _ _ h => h)
    common (neighborhood_smaller D c) _ (fun U => neighborhoodOrdinaryIso R D c U n)
    (fun h => neighborhoodOrdinaryIso_naturality R D c h n)

end CodexAIGC.SNCNormalTorusOrdinaryCohomology

#print axioms CodexAIGC.SNCNormalTorusOrdinaryCohomology.neighborhoodOrdinaryIso_naturality
#print axioms CodexAIGC.SNCNormalTorusOrdinaryCohomology.directImagePresheafStalk
