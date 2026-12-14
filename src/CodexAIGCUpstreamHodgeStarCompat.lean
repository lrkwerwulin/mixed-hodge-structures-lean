/-
Copyright (c) 2026 Kirill Kondrashov. All rights reserved.
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Copyright (c) 2023 Oliver Nash. All rights reserved.
Released under Apache 2.0 license; see CodexAIGC.UpstreamHodgeStar.LICENSE.
Authors: Kirill Kondrashov, Oliver Nash, Yaël Dillies,
Daniel Morrison, Antoine Chambert-Loir, and the mathlib contributors.
Compatibility additions extracted from upstream PR #43140, head
88f6ad6c80cf7540004461fa870a699b1654a126:
https://github.com/leanprover-community/mathlib4/pull/43140
Prepared/unverified; shared mathlib pin is unchanged.
-/
import Mathlib.Data.Set.PowersetCard
import Mathlib.Order.Hom.PowersetCard
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Set.powersetCard
variable {I : Type*} {n m : ℕ}

theorem nonempty_iff [Fintype I] :
    Nonempty (Set.powersetCard I n) ↔ n ≤ Fintype.card I := by
  refine ⟨fun ⟨⟨s, hs⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : s.card = n := by simpa using hs
    exact Finset.card_le_univ s
  · obtain ⟨s, -, rfl⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I)) (by simpa)
    exact ⟨s, by simp⟩

lemma disjoint_iff_eq_compl [Fintype I] [DecidableEq I] (hm : m+n=Fintype.card I)
    {s : powersetCard I m} {t : powersetCard I n} :
    Disjoint s.val t.val ↔ s = powersetCard.compl hm t := by
  rw [powersetCard.eq_iff_subset,powersetCard.coe_compl,Finset.subset_compl_iff_disjoint_right]

variable [LinearOrder I]

protected def sign [Fintype I] (s : powersetCard I n) : ℤˣ :=
  have : ∃ m, n + m = Fintype.card I := Nat.le.dest <| powersetCard.nonempty_iff.mp ⟨s⟩
  letI t := (powersetCard.compl this.choose_spec).symm s
  have H : Disjoint s.val t.val := by
    rw [powersetCard.disjoint_iff_eq_compl,Equiv.apply_symm_apply]
    exact this.choose_spec
  (powersetCard.permOfDisjoint (s := s) (t := t) H).sign

lemma sign_eq_permOfDisjoint_sign [Fintype I] (hkl : n+m=Fintype.card I)
    (s : powersetCard I n) (t : powersetCard I m) (hst : Disjoint s.val t.val) :
    powersetCard.sign s = (powersetCard.permOfDisjoint hst).sign := by
  have h : ∃ m, n + m = Fintype.card I := Nat.le.dest <| powersetCard.nonempty_iff.mp ⟨s⟩
  obtain rfl : m = h.choose := by have := h.choose_spec; omega
  obtain rfl : t = (powersetCard.compl h.choose_spec).symm s :=
    (Equiv.eq_symm_apply _).mpr ((powersetCard.disjoint_iff_eq_compl h.choose_spec).mp hst).symm
  rfl

end Set.powersetCard

namespace LinearMap
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

@[nontriviality]
lemma isPerfPair_of_subsingleton [Subsingleton R] (p : M →ₗ[R] N →ₗ[R] R) :
    p.IsPerfPair where
  bijective_left := by
    haveI : Subsingleton M := Module.subsingleton R _
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  bijective_right := by
    haveI : Subsingleton N := Module.subsingleton R _
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end LinearMap


