import CodexAIGCSec02ResidueWeightExact
import CodexAIGCSec02ResidueJointLocalLifts
import CodexAIGCSec02ResidueSeparatedLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CodexAIGC.Sec02ResidueWeightEpi

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafFilteredComplexData Sec02PointwiseResidueRestriction
open Sec02ResidueWeightEvaluation Sec02ResidueWeightSheafSections Sec02ResidueWeightExact

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem term_zero (m : ℕ) (n : ℤ) (hn : n < (m : ℤ)) :
    IsZero ((residueSumTarget D m).X n) := by
  let M := multipleIntersectionModel D m
  have hzero : IsZero ((holomorphicDeRham M.analytic).X (n + -(m : ℤ))) :=
    (holomorphicDeRhamNat M.analytic).isZero_extend_X ComplexShape.embeddingUpNat _ (by
      intro p hp
      change (p : ℤ) = n + -(m : ℤ) at hp
      omega)
  exact (TopCat.Sheaf.pushforward (ModuleCat ℂ) M.map).map_isZero hzero

private theorem entry_other_zero {p : ℕ} {m : ℤ} (J : Finset (Fin D.count)) (q : ℕ)
    (hp : p = J.card + q) (c : Cover D p m) (hc : CoverLaw D c)
    (r : (logWeightSubcomplex D m : Complex ℂ X.space) ⟶ ordinaryResidueTarget D J)
    (hr : r ≫ ordinaryResidueInclusion D J = (logWeightSubcomplex D m).arrow ≫ residueMap D J)
    (U : Opens X.space) (a : logWeightSubmodule D U p m)
    (ha : residueSections D J q U (cast (congrArg (LogarithmicForm D U) hp) a.val) = 0) :
    ((r.f (p : ℤ)).hom.app (op U)).hom (entry D c U a) = 0 := by
  subst p
  have h := ordinary_residue_entry D J q c hc r hr U a 0
    (by simpa only [cast_eq, map_zero] using ha)
  exact h.trans (ordinaryEntry_zero D J q U)

/-- The simultaneous residue is epimorphic in each degree. The local
preimages for one summand vanish in every other summand. -/
theorem epi_at (m : ℕ) (r : SumMap D m)
    (π : ∀ I : IntersectionIndex D m, Projection D m I) (hr : BranchLaw D m r π)
    (hπ : ∀ n, IsIso (Pi.lift (fun I => (π I).f n))) (n : ℤ) : Epi (r.f n) := by
  by_cases hn : (m : ℤ) ≤ n
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    have he : n = ((m + q : ℕ) : ℤ) := by omega
    subst n
    apply Sec02ResidueJointLocalLifts.epi_of_separated_lifts
      (fun I : IntersectionIndex D m => (ordinaryResidueTarget D I.val).X ((m + q : ℕ) : ℤ))
      (fun I => (π I).f ((m + q : ℕ) : ℤ)) (hπ ((m + q : ℕ) : ℤ))
    intro V J b x hx
    rcases J with ⟨I, hI⟩
    subst m
    let J : IntersectionIndex D I.card := ⟨I, rfl⟩
    obtain ⟨a, rfl⟩ := ordinaryEntry_surjective D I q V b
    obtain ⟨U, hUV, hxU, u, hu, hother⟩ := Sec02ResidueSeparatedLift.exists_near_ambient D I q a x hx
    obtain ⟨c, _, hc⟩ := exists_cover D (I.card + q) I.card
    refine ⟨U, hUV, hxU, entry D c U u, ?_, ?_⟩
    · have h := ordinary_residue_entry D I q c hc (r ≫ π J) (hr J) U u _ hu
      exact h.trans (ordinaryEntry_restrict D I q hUV a).symm
    · intro K hK
      have hKI : K.val ≠ I := fun h => hK (Subtype.ext h)
      have hk := hother K.val K.property.symm hKI
      exact entry_other_zero D K.val q (congrArg (· + q) K.property.symm) c hc
        (r ≫ π K) (hr K) U u hk
  · exact (term_zero D m n (lt_of_not_ge hn)).epi _

/-- The native cokernel of the lower-weight inclusion is identified with
the shifted de Rham complex of the disjoint union of the intersections. -/
theorem graded_isIso (m : ℕ) (r : SumMap D m)
    (π : ∀ I : IntersectionIndex D m, Projection D m I) (hr : BranchLaw D m r π)
    (hπ : ∀ n, IsIso (Pi.lift (fun I => (π I).f n)))
    (hlower : (logWeight D).gradedInclusion m ≫ r = 0) :
    IsIso (cokernel.desc ((logWeight D).gradedInclusion m) r hlower) :=
  graded_desc_isIso D m r π hr hlower (epi_at D m r π hr hπ)

#print axioms epi_at
#print axioms graded_isIso

end CodexAIGC.Sec02ResidueWeightEpi
