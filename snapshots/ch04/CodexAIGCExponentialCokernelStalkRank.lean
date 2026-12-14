import CodexAIGCFiniteClosedConstantStalkRank
import CodexAIGCAdaptedChartActiveComponents
import CodexAIGCKoszulCohomologyDefinitions

/-! SOURCE CANDIDATE, NOT NATIVE-CHECKED.
Instantiate the actual finite closed-sheet stalk calculation on the chosen
analytic normalization D^(m). For m=1 the original rational exponential
cokernel is the actual direct image of that constant sheaf, so its stalk has
finite rank equal to the number of actual components through the point.
No Koszul comparison or desired Phi quasi-isomorphism is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace CodexAIGC.ExponentialCokernelStalkRank
open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
open AdaptedChartActiveComponents ModuleSheafOpenPieces
attribute [local instance] Classical.propDecidable

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- The actual global divisor components containing the specified point. -/
def activeComponents (x : X.space) : Finset (Fin D.count) :=
  Finset.univ.filter (fun j => x ∈ D.component j)

abbrev normalizationPiece (m : ℕ) (I : IntersectionIndex D m) :
    Opens (multipleIntersectionModel D m).analytic.space :=
  FiniteSigmaClosedCover.piece (multipleIntersectionModel D m).underlying I

theorem normalizationPiece_closed (m : ℕ) (I : IntersectionIndex D m) :
    IsClosedEmbedding (inclusion (normalizationPiece D m I) ≫
      (multipleIntersectionModel D m).map).hom :=
  FiniteSigmaClosedCover.closed_restriction (multipleIntersectionModel D m).underlying
    (multipleIntersectionModel D m).map
    (fun J : IntersectionIndex D m => (intersectionInclusion D J.val).hom)
    (fun J => (intersectionSet_closed D J.val).isClosedEmbedding_subtypeVal)
    (by
      intro J z
      change multipleIntersectionMap D m
        ((multipleIntersectionModel D m).underlying
          ((multipleIntersectionModel D m).underlying.symm ⟨J, z⟩)) = z.val
      rw [(multipleIntersectionModel D m).underlying.apply_symm_apply]
      rfl) I

theorem mem_normalizationPiece_range_iff (m : ℕ) (I : IntersectionIndex D m)
    (x : X.space) :
    x ∈ Set.range (inclusion (normalizationPiece D m I) ≫
      (multipleIntersectionModel D m).map).hom ↔ x ∈ intersectionSet D I.val := by
  let A := multipleIntersectionModel D m
  constructor
  · rintro ⟨y, hy⟩
    have hyp : A.underlying y.val ∈ Set.range (Sigma.mk I) := y.property
    obtain ⟨z, hz⟩ := hyp
    have he : z.val = x := by
      change multipleIntersectionMap D m ⟨I, z⟩ = x
      rw [hz]
      exact hy
    exact he ▸ z.property
  · intro hx
    let z : intersectionSpace D I.val := ⟨x, hx⟩
    let a := A.underlying.symm ⟨I, z⟩
    have ha : a ∈ normalizationPiece D m I := by
      change A.underlying (A.underlying.symm ⟨I, z⟩) ∈ Set.range (Sigma.mk I)
      exact ⟨z, (A.underlying.apply_symm_apply ⟨I, z⟩).symm⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    change multipleIntersectionMap D m (A.underlying (A.underlying.symm ⟨I, z⟩)) = x
    rw [A.underlying.apply_symm_apply]
    rfl

def intersectionAtEquiv (m : ℕ) (x : X.space) :
    {I : IntersectionIndex D m // x ∈ intersectionSet D I.val} ≃
      ↥((activeComponents D x).powersetCard m) where
  toFun I := ⟨I.val.val, Finset.mem_powersetCard.mpr ⟨by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, I.property j hj⟩,
    I.val.property⟩⟩
  invFun I := ⟨⟨I.val, (Finset.mem_powersetCard.mp I.property).2⟩, by
    intro j hj
    exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp I.property).1 hj)).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem normalizationPiece_count (m : ℕ) (x : X.space) :
    (Finset.univ.filter (fun I : IntersectionIndex D m =>
      x ∈ Set.range (inclusion (normalizationPiece D m I) ≫
        (multipleIntersectionModel D m).map).hom)).card =
      (activeComponents D x).card.choose m := by
  have hfilter : (Finset.univ.filter (fun I : IntersectionIndex D m =>
      x ∈ Set.range (inclusion (normalizationPiece D m I) ≫
        (multipleIntersectionModel D m).map).hom)) =
      Finset.univ.filter (fun I : IntersectionIndex D m => x ∈ intersectionSet D I.val) :=
    Finset.filter_congr (fun I _ => mem_normalizationPiece_range_iff D m I x)
  rw [hfilter]
  calc
    _ = Fintype.card {I : IntersectionIndex D m // x ∈ intersectionSet D I.val} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card ↥((activeComponents D x).powersetCard m) :=
      Fintype.card_congr (intersectionAtEquiv D m x)
    _ = _ := by rw [Fintype.card_coe, Finset.card_powersetCard]

theorem normalization_finite (K : Type) [Field K] (m : ℕ) (x : X.space) :
    Module.Finite K (moduleSheafStalk K
      ((TopCat.Sheaf.pushforward (ModuleCat K) (multipleIntersectionModel D m).map).obj
        (constantSheaf K (multipleIntersectionModel D m).analytic.space)) x) :=
  FiniteClosedConstantStalkRank.pushed_finite K (multipleIntersectionModel D m).map
    (normalizationPiece D m)
    (FiniteSigmaClosedCover.disjoint (multipleIntersectionModel D m).underlying)
    (FiniteSigmaClosedCover.cover (multipleIntersectionModel D m).underlying)
    (normalizationPiece_closed D m) x

theorem normalization_finrank (K : Type) [Field K] (m : ℕ) (x : X.space) :
    Module.finrank K (moduleSheafStalk K
      ((TopCat.Sheaf.pushforward (ModuleCat K) (multipleIntersectionModel D m).map).obj
        (constantSheaf K (multipleIntersectionModel D m).analytic.space)) x) =
      (activeComponents D x).card.choose m := by
  rw [FiniteClosedConstantStalkRank.pushed_finrank_count K
    (multipleIntersectionModel D m).map (normalizationPiece D m)
    (FiniteSigmaClosedCover.disjoint (multipleIntersectionModel D m).underlying)
    (FiniteSigmaClosedCover.cover (multipleIntersectionModel D m).underlying)
    (normalizationPiece_closed D m) x]
  exact normalizationPiece_count D m x

def rationalCokernelStalkIso (x : X.space) :
    moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x ≅
      moduleSheafStalk ℚ
        ((TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionModel D 1).map).obj
          (constantSheaf ℚ (multipleIntersectionModel D 1).analytic.space)) x :=
  (FiniteClosedConstantStalkRank.stalk ℚ x).mapIso
    (Classical.choice (exponentialRational_cokernel D))

theorem rationalCokernel_finite (x : X.space) :
    Module.Finite ℚ (moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x) := by
  letI := normalization_finite D ℚ 1 x
  let e := (rationalCokernelStalkIso D x).toLinearEquiv.symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem rationalCokernel_finrank (x : X.space) :
    Module.finrank ℚ (moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x) =
      Fintype.card (ComponentAt D x) := by
  calc
    _ = Module.finrank ℚ (moduleSheafStalk ℚ
        ((TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionModel D 1).map).obj
          (constantSheaf ℚ (multipleIntersectionModel D 1).analytic.space)) x) :=
      (rationalCokernelStalkIso D x).toLinearEquiv.finrank_eq
    _ = (activeComponents D x).card := by
      rw [normalization_finrank, Nat.choose_one_right]
    _ = Fintype.card (ComponentAt D x) := (Fintype.card_subtype _).symm

end CodexAIGC.ExponentialCokernelStalkRank

#print axioms CodexAIGC.ExponentialCokernelStalkRank.normalizationPiece_closed
#print axioms CodexAIGC.ExponentialCokernelStalkRank.mem_normalizationPiece_range_iff
#print axioms CodexAIGC.ExponentialCokernelStalkRank.intersectionAtEquiv
#print axioms CodexAIGC.ExponentialCokernelStalkRank.normalizationPiece_count
#print axioms CodexAIGC.ExponentialCokernelStalkRank.normalization_finite
#print axioms CodexAIGC.ExponentialCokernelStalkRank.normalization_finrank
#print axioms CodexAIGC.ExponentialCokernelStalkRank.rationalCokernelStalkIso
#print axioms CodexAIGC.ExponentialCokernelStalkRank.rationalCokernel_finite
#print axioms CodexAIGC.ExponentialCokernelStalkRank.rationalCokernel_finrank
