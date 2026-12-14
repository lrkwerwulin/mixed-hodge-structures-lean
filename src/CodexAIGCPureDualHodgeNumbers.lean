import CodexAIGCPureTensorFiltration
import CodexAIGCHodgeNumbers
import CodexAIGCMixedStrictness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Dual Hodge indices and dimensions, proved from actual annihilators. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open Complexification
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Pulling an annihilator back across the genuine dual comparison preserves its dimension. -/
def rationalDualAnnihilatorEquiv (P : Submodule ℂ (Carrier V)) :
    rationalDualAnnihilator P ≃ₗ[ℂ] P.dualAnnihilator :=
  (Submodule.equivMapOfInjective dualComplexificationEquiv.toLinearMap
    dualComplexificationEquiv.injective (rationalDualAnnihilator P)).trans
    (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_surjective dualComplexificationEquiv.surjective P.dualAnnihilator))

theorem rationalDualAnnihilator_sup (P Q : Submodule ℂ (Carrier V)) :
    rationalDualAnnihilator (P ⊔ Q) = rationalDualAnnihilator P ⊓ rationalDualAnnihilator Q := by
  simp only [rationalDualAnnihilator,Submodule.dualAnnihilator_sup_eq,Submodule.comap_inf]

namespace PureHodgeStructure
variable {k : ℤ}

/-- All components other than a chosen component, in the original complexification. -/
def otherComponents (H : PureHodgeStructure V k) (a : ℤ) : Submodule ℂ (Carrier V) :=
  ⨆ t : ℤ,⨆ (_ : t≠a),H.component t (k-t)

theorem conjugate_hodge_step_eq_lower (H : PureHodgeStructure V k) (a : ℤ) :
    conjSubmodule (H.hodge.step (k-a+1)) = ⨆ t : ℤ,⨆ (_ : t<a),H.component t (k-t) := by
  let D := HodgeDecomposition.ofPure H
  have hs : D.step (k-a+1) = H.hodge.step (k-a+1) := by
    rw [H.step_eq_iSup_components]
    simp only [D,HodgeDecomposition.step,HodgeDecomposition.ofPure,iSup_subtype]
  rw [← hs]
  exact D.conjugate_step a

theorem otherComponents_eq (H : PureHodgeStructure V k) (a : ℤ) :
    H.otherComponents a = H.hodge.step (a+1) ⊔ conjSubmodule (H.hodge.step (k-a+1)) := by
  rw [H.step_eq_iSup_components (a+1),H.conjugate_hodge_step_eq_lower a]
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => ?_
    by_cases hh : a+1 ≤ t
    · exact (le_iSup (fun t : {t : ℤ // a+1 ≤ t} => H.component t.val (k-t.val)) ⟨t,hh⟩).trans le_sup_left
    · have hinc : H.component t (k-t) ≤ ⨆ t : ℤ,⨆ (_ : t<a),H.component t (k-t) :=
        le_iSup_of_le t (le_iSup_of_le (by omega) le_rfl)
      exact hinc.trans le_sup_right
  · refine sup_le (iSup_le fun t => ?_) (iSup_le fun t => iSup_le fun ht => ?_)
    · exact le_iSup_of_le t.val (le_iSup_of_le (by have := t.property; omega) le_rfl)
    · exact le_iSup_of_le t (le_iSup_of_le (by omega) le_rfl)

theorem component_isCompl_otherComponents (H : PureHodgeStructure V k) (a : ℤ) :
    IsCompl (H.component a (k-a)) (H.otherComponents a) := by
  have h := splitFamily_isCompl (fun t : ℤ => H.component t (k-t)) H.components_isInternal {a}
  simpa only [Set.mem_singleton_iff,Set.mem_compl_iff,iSup_iSup_eq_left,otherComponents] using h

/-- The actual dual component annihilates precisely the complement of the opposite primal component. -/
theorem dual_component_eq_annihilator (H : PureHodgeStructure V k) (p : ℤ) :
    H.dual.component p (-k-p) = rationalDualAnnihilator (H.otherComponents (-p)) := by
  rw [H.dual.component_on_weight p (-k-p) (by omega)]
  simp only [dual_hodge_step]
  rw [rationalDualAnnihilator_conjugate,← rationalDualAnnihilator_sup,H.otherComponents_eq (-p)]
  congr 1
  have h1 : 1-p=(-p)+1 := by omega
  have h2 : 1-(-k-p)=k-(-p)+1 := by omega
  rw [h1,h2]

/-- Canonical identification with the complex dual of the opposite primal Hodge component. -/
def dualComponentEquiv (H : PureHodgeStructure V k) (p : ℤ) :
    H.dual.component p (-k-p) ≃ₗ[ℂ] Module.Dual ℂ (H.component (-p) (k-(-p))) :=
  (LinearEquiv.ofEq _ _ (H.dual_component_eq_annihilator p)).trans
    ((rationalDualAnnihilatorEquiv (H.otherComponents (-p))).trans
      ((H.otherComponents (-p)).dualQuotEquivDualAnnihilator.symm.trans
        (((H.otherComponents (-p)).quotientEquivOfIsCompl (H.component (-p) (k-(-p)))
          (H.component_isCompl_otherComponents (-p)).symm).dualMap.symm)))

/-- The dual Hodge numbers reverse both indices on the actual rational dual. -/
theorem dual_hodgeNumber (H : PureHodgeStructure V k) (p q : ℤ) :
    H.dual.hodgeNumber p q = H.hodgeNumber (-p) (-q) := by
  by_cases hpq : p+q=-k
  · have hq : q=-k-p := by omega
    rw [hq]
    unfold hodgeNumber
    rw [H.dual_component_eq_annihilator p]
    have he := (rationalDualAnnihilatorEquiv (H.otherComponents (-p))).finrank_eq
    have hc := Submodule.finrank_add_eq_of_isCompl (H.component_isCompl_otherComponents (-p))
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (H.otherComponents (-p))
    have hi : -(-k-p)=k-(-p) := by omega
    rw [hi]
    omega
  · rw [H.dual.hodgeNumber_off_weight p q hpq,H.hodgeNumber_off_weight (-p) (-q) (by omega)]

end PureHodgeStructure
end CodexAIGC.MixedHodge


