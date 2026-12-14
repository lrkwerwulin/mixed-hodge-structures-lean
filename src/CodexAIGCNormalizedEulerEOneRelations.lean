import CodexAIGCNormalizedEulerE2Comparison
import CodexAIGCPureCohomologyEuler
import CodexAIGCEulerEOneBoundaryIso

/-! The actual E1 differential-pair K0 relation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification
namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

def eOneIncomingBoundaryClass (a n : ℤ) : MixedGrothendieckGroup.{u} :=
  MixedGrothendieckGroup.objectClass (PureEuler.object (H.eOneIncomingMorphism a n).image)

def eOneOutgoingBoundaryClass (a n : ℤ) : MixedGrothendieckGroup.{u} :=
  MixedGrothendieckGroup.objectClass (PureEuler.object (H.eOneDifferentialMorphism a n).image)

def eTwoCohomologyMorphism (a n : ℤ) :
    PureHodgeMorphism (H.eTwoPure a n) (H.eOneCohomologyPure a n) where
  linear := (H.filtered.nextPageEquiv 1 a n).toLinearMap
  preserves p := by
    change (((H.eOneCohomologyPure a n).hodge.step p).comap
      ((H.filtered.nextPageEquiv 1 a n).toLinearMap.baseChange ℂ)).map
        ((H.filtered.nextPageEquiv 1 a n).toLinearMap.baseChange ℂ) ≤ _
    exact Submodule.map_comap_le _ _

def eTwoCohomologyIso (a n : ℤ) :
    H.eTwoMixedObject a n ≅ PureEuler.object (H.eOneCohomologyPure a n) :=
  MixedHodgeCat.isoOfBijective (H.eTwoCohomologyMorphism a n).toMixed
    (H.filtered.nextPageEquiv 1 a n).bijective

/-- No numerical cohomology fields: E2 is the actual pure d1 kernel/image quotient. -/
theorem eOne_eTwo_local_class (a n : ℤ) :
    MixedGrothendieckGroup.objectClass (H.eOneMixedObject a n) =
      MixedGrothendieckGroup.objectClass (H.eTwoMixedObject a n) +
        H.eOneIncomingBoundaryClass a n + H.eOneOutgoingBoundaryClass a n := by
  have he := PureEuler.cohomology_class (H.eOneIncomingSource a n) (H.eOnePure a n)
    (H.eOneDifferentialTarget a n) (H.eOneIncomingMorphism a n)
    (H.eOneDifferentialMorphism a n) (H.filtered.spectralDifferential_comp_incoming 1 a n)
  change MixedGrothendieckGroup.objectClass (PureEuler.object (H.eOneCohomologyPure a n)) = _ at he
  rw [← MixedGrothendieckGroup.objectClass_iso (H.eTwoCohomologyIso a n)] at he
  change MixedGrothendieckGroup.objectClass (H.eTwoMixedObject a n) =
    MixedGrothendieckGroup.objectClass (H.eOneMixedObject a n) -
      H.eOneIncomingBoundaryClass a n - H.eOneOutgoingBoundaryClass a n at he
  rw [he]
  abel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Adjacent E1 differentials have precisely the same actual image Hodge structure. -/
theorem eOne_boundaryClass_shift (a n : ℤ) :
    H.eOneIncomingBoundaryClass a n = H.eOneOutgoingBoundaryClass (a+1) (n-1) := by
  unfold eOneIncomingBoundaryClass eOneOutgoingBoundaryClass
  apply congrArg MixedGrothendieckGroup.objectClass
  exact PureEuler.indexed_image_object_eq
    (fun i : ℤ × ℤ => H.filtered.SpectralPage 1 i.1 i.2)
    (fun i => i.1+i.2) (fun i => H.eOnePure i.1 i.2)
    (H.eOnePure (a+1) (n-1)) (a,n) (a+1-1,n-1+1)
    (by apply Prod.ext <;> dsimp <;> omega) (by omega) (by omega)
    (H.eOneIncomingMorphism a n) (H.eOneDifferentialMorphism (a+1) (n-1))
    (H.eOne_incoming_differential_heq a n)

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge





