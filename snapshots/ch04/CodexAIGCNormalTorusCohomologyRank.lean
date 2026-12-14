import CodexAIGCAddCircleProductCohomologyStep
import CodexAIGCContractibleContinuousCohomologyZero
import CodexAIGCPuncturedPolydiskOrdinaryCohomology
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Nat.Choose.Basic

/-! The actual normal torus has free cohomology of binomial rank.
The induction uses the two-arc restriction maps and works over the
original coefficient ring, including the integral coefficient ring. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace CodexAIGC.NormalTorusCohomologyRank

open AddCircleTwoArcCover PuncturedPolydiskNormalHomotopy
open MixedHodge.ContinuousSingular MixedHodge.RingContinuousSingular
open MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R]

private abbrev Power (d : ℕ) := Fin d → AddCircle (1 : ℝ)

private def powerSucc (d : ℕ) : Power (d + 1) ≃ₜ (AddCircle (1 : ℝ) × Power d) :=
  let e : Power (d + 1) ≃ₜ Power (1 + d) :=
    Homeomorph.piCongrLeft (Y := fun _ => AddCircle (1 : ℝ)) (finCongr (Nat.add_comm d 1))
  e.trans ((Fin.appendHomeomorph 1 d).symm.trans
    ((Homeomorph.piUnique (fun _ : Fin 1 => AddCircle (1 : ℝ))).prodCongr (Homeomorph.refl _)))

private theorem powerZero_contractible : ContractibleSpace (Power 0) := by
  let f : Power 0 := fun i => i.elim0
  let e : Power 0 ≃ₜ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => f
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := fun u => by cases u; rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact ⟨⟨e.toHomotopyEquiv⟩⟩

private def finPowerAdd (a b : ℕ) :
    ((Fin a → R) × (Fin b → R)) ≃ₗ[R] (Fin (a + b) → R) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) R R).symm.trans
    (LinearEquiv.piCongrLeft R (fun _ : Fin (a + b) => R) finSumFinEquiv)

theorem finitePower (d n : ℕ) :
    Nonempty (continuousCohomology R (Power d) n ≃ₗ[R] (Fin (d.choose n) → R)) := by
  induction d generalizing n with
  | zero =>
      letI := powerZero_contractible
      cases n with
      | zero =>
          rw [Nat.choose_zero_right]
          exact ⟨(contractible_continuousCohomologyZeroIso R (Power 0)).symm.toLinearEquiv.trans
            (LinearEquiv.funUnique (Fin 1) R R).symm⟩
      | succ n =>
          rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos n)]
          let hL := contractible_continuousCochain_positive_homology_isZero R (Power 0) n
          letI : Subsingleton (Fin 0 → R) := ⟨fun _ _ => funext fun i => i.elim0⟩
          let hR : IsZero (ModuleCat.of R (Fin 0 → R)) :=
            ModuleCat.isZero_iff_subsingleton.mpr inferInstance
          exact ⟨(hL.iso hR).toLinearEquiv⟩
  | succ d ih =>
      let e := (continuousHomotopyCohomologyIso R (powerSucc d).toHomotopyEquiv n).symm.toLinearEquiv
      cases n with
      | zero =>
          rw [Nat.choose_zero_right]
          obtain ⟨h⟩ := circleProductCohomologyZero R (Power d)
          obtain ⟨g⟩ := ih 0
          rw [Nat.choose_zero_right] at g
          exact ⟨e.trans (h.trans g)⟩
      | succ n =>
          rw [Nat.choose_succ_succ]
          obtain ⟨g⟩ := ih n
          obtain ⟨h⟩ := ih (n + 1)
          letI : Module.Projective R (continuousCohomology R (Power d) (n + 1)) :=
            Module.Projective.of_equiv' h.symm
          obtain ⟨s⟩ := circleProductCohomologySucc R (Power d) n
          exact ⟨e.trans (s.trans ((g.prodCongr h).trans (finPowerAdd R _ _)))⟩

theorem continuous {d : ℕ} (K : Finset (Fin d)) (n : ℕ) :
    Nonempty (continuousCohomology R (NormalTorus K) n ≃ₗ[R] (Fin (K.card.choose n) → R)) := by
  let e : ↥K ≃ Fin K.card := (Fintype.equivFin ↥K).trans
    (finCongr (Fintype.card_coe K))
  let E : NormalTorus K ≃ₜ Power K.card :=
    Homeomorph.piCongrLeft (Y := fun _ => AddCircle (1 : ℝ)) e
  obtain ⟨h⟩ := finitePower R K.card n
  exact ⟨(continuousHomotopyCohomologyIso R E.toHomotopyEquiv n).symm.toLinearEquiv.trans h⟩

theorem ordinary {d : ℕ} (K : Finset (Fin d)) (n : ℕ) :
    Nonempty (ordinaryCohomology R (TopCat.of (NormalTorus K)) (n : ℤ) ≃ₗ[R]
      (Fin (K.card.choose n) → R)) := by
  letI := normal_metrizable K
  obtain ⟨h⟩ := continuous R K n
  exact ⟨(continuousCohomologyIsoOrdinary R (normal_locallyContractible K) n).symm.toLinearEquiv.trans h⟩

end CodexAIGC.NormalTorusCohomologyRank

#print axioms CodexAIGC.NormalTorusCohomologyRank.finitePower
#print axioms CodexAIGC.NormalTorusCohomologyRank.continuous
#print axioms CodexAIGC.NormalTorusCohomologyRank.ordinary
