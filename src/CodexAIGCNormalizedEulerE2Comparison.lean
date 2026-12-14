import CodexAIGCNormalizedHodgeEulerSupport
import CodexAIGCMixedPureGrothendieckComparison

/-! Actual E2-to-total-weight comparison for finite Euler calculations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification

private def eulerQuotientCongr {V : Type u} [AddCommGroup V] [Module ℚ V]
    (P Q P' Q' : Submodule ℚ V) (hp : P=P') (hq : Q=Q') :
    GradedQuotient P Q ≃ₗ[ℚ] GradedQuotient P' Q' := by
  subst P'; subst Q'; exact LinearEquiv.refl ℚ _

private theorem eulerQuotientCongr_hodge {V : Type u} [AddCommGroup V] [Module ℚ V]
    (P Q P' Q' : Submodule ℚ V) (hp : P=P') (hq : Q=Q')
    (F : DecreasingFiltration ℂ (Carrier V)) (p : ℤ) :
    (relativeHodge P Q F).step p = ((relativeHodge P' Q' F).step p).comap
      ((eulerQuotientCongr P Q P' Q' hp hq).toLinearMap.baseChange ℂ) := by
  subst P'; subst Q'
  simp [eulerQuotientCongr]

namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

def totalGradedReindexEquiv (a n : ℤ) :
    (H.cohomologyMixed n).weight.Graded (a+n) ≃ₗ[ℚ]
      (H.filtered.cohomologyWeight n).Graded a :=
  eulerQuotientCongr _ _ _ _ (by
    rw [H.cohomologyMixed_weight_step]
    congr 1; omega) (by
    rw [H.cohomologyMixed_weight_step]
    congr 1; omega)

theorem totalGradedReindexEquiv_hodge (a n p : ℤ) :
    ((H.cohomologyMixed n).graded (a+n)).hodge.step p =
      ((H.cohomologyGradedPure a n).hodge.step p).comap
        ((H.totalGradedReindexEquiv a n).toLinearMap.baseChange ℂ) := by
  exact eulerQuotientCongr_hodge _ _ _ _ _ _ (H.filtered.cohomologyHodge n) p

def totalGradedReindexMorphism (a n : ℤ) :
    PureHodgeMorphism ((H.cohomologyMixed n).graded (a+n))
      (H.cohomologyGradedPure a n) where
  linear := (H.totalGradedReindexEquiv a n).toLinearMap
  preserves p := by
    rw [H.totalGradedReindexEquiv_hodge a n p]
    exact Submodule.map_comap_le _ _

def totalGradedReindexIso (a n : ℤ) :
    PureHodgeCat.mk (ModuleCat.of ℚ ((H.cohomologyMixed n).weight.Graded (a+n)))
      ((H.cohomologyMixed n).graded (a+n)) ≅
    PureHodgeCat.mk (ModuleCat.of ℚ ((H.filtered.cohomologyWeight n).Graded a))
      (H.cohomologyGradedPure a n) :=
  PureHodgeCat.isoOfBijective (H.totalGradedReindexMorphism a n)
    (H.totalGradedReindexEquiv a n).bijective

def eTwoMixedObject (a n : ℤ) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (H.filtered.SpectralPage 2 a n)
  hodge := (H.eTwoPure a n).toMixed

/-- E2 is the actual total-cohomology weight graded piece, including its Hodge filtration. -/
def eTwoTotalGradedIso (a n : ℤ) :
    H.eTwoMixedObject a n ≅ MixedHodgeCat.weightGradedObject (H.cohomologyObject n) (a+n) := by
  let e := H.eTwoGradedCohomologyIso a n ≪≫ (H.totalGradedReindexIso a n).symm
  exact MixedHodgeCat.isoOfBijective e.hom.toMixed
    ⟨PureHodgeCat.linear_injective_of_mono e.hom, PureHodgeCat.linear_surjective_of_epi e.hom⟩

 theorem eTwo_objectClass (a n : ℤ) :
    MixedGrothendieckGroup.objectClass (H.eTwoMixedObject a n) =
      MixedGrothendieckGroup.objectClass
        (MixedHodgeCat.weightGradedObject (H.cohomologyObject n) (a+n)) :=
  MixedGrothendieckGroup.objectClass_iso (H.eTwoTotalGradedIso a n)

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
