import CodexAIGCRealPureHodge
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Int.Interval

noncomputable section
open scoped DirectSum

namespace CodexAIGC.MixedHodge.RealPureHodgeStructure

open RealComplexification

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {k : ℤ}

theorem component_le_step (H : RealPureHodgeStructure V k) (p q : ℤ) :
    H.component p q ≤ H.hodge.step p := by
  by_cases h : p + q = k
  · rw [H.component_on_weight p q h]
    exact inf_le_left
  · rw [H.component_off_weight p q h]
    exact bot_le

theorem successor_opposed (H : RealPureHodgeStructure V k) (p : ℤ) :
    IsCompl (H.hodge.step (p + 1)) (conjSubmodule (H.hodge.step (k - p))) := by
  have hi : k - (p + 1) + 1 = k - p := by omega
  simpa only [hi] using H.opposed (p + 1)

/-- Opposedness splits every filtration step into the next step and its Hodge component. -/
theorem step_split (H : RealPureHodgeStructure V k) (p : ℤ) :
    H.hodge.step p = H.hodge.step (p + 1) ⊔ H.component p (k - p) := by
  have hp : H.hodge.step (p + 1) ≤ H.hodge.step p := H.hodge.antitone (by omega)
  have hc := H.successor_opposed p
  calc
    H.hodge.step p =
        (H.hodge.step (p + 1) ⊔ conjSubmodule (H.hodge.step (k - p))) ⊓
          H.hodge.step p := by rw [hc.sup_eq_top, top_inf_eq]
    _ = H.hodge.step (p + 1) ⊔
          (conjSubmodule (H.hodge.step (k - p)) ⊓ H.hodge.step p) :=
      sup_inf_assoc_of_le _ hp
    _ = H.hodge.step (p + 1) ⊔ H.component p (k - p) := by
      rw [H.component_on_weight p (k - p) (by omega), inf_comm]

theorem step_component_disjoint (H : RealPureHodgeStructure V k) (p : ℤ) :
    Disjoint (H.hodge.step (p + 1)) (H.component p (k - p)) := by
  rw [H.component_on_weight p (k - p) (by omega)]
  exact (H.successor_opposed p).disjoint.mono_right inf_le_right

/-- The Hodge filtration is recovered from its components at and above each index. -/
theorem step_eq_iSup_components (H : RealPureHodgeStructure V k) (p : ℤ) :
    H.hodge.step p = ⨆ r : {r : ℤ // p ≤ r}, H.component r (k - r) := by
  apply le_antisymm
  · obtain ⟨a, b, ha, hb⟩ := H.hodge.bounded
    by_cases hpb : p ≤ b
    · have hbound : ∀ n : ℤ, n ≤ b → H.hodge.step n ≤
          ⨆ r : {r : ℤ // n ≤ r}, H.component r (k - r) := by
        apply Int.leInductionDown
        · rw [hb]
          exact bot_le
        · intro n hn ih
          rw [H.step_split (n - 1)]
          apply sup_le
          · have heq : n - 1 + 1 = n := by omega
            rw [heq]
            refine ih.trans ?_
            apply iSup_le
            intro r
            exact le_iSup_of_le ⟨r, by omega⟩ le_rfl
          · exact le_iSup_of_le ⟨n - 1, le_rfl⟩ le_rfl
      exact hbound p hpb
    · have hle : H.hodge.step p ≤ H.hodge.step b := H.hodge.antitone (by omega)
      rw [hb] at hle
      exact hle.trans bot_le
  · apply iSup_le
    intro r
    exact (H.component_le_step r (k - r)).trans (H.hodge.antitone r.property)

/-- All Hodge components span the genuine complexification. -/
theorem iSup_components_eq_top (H : RealPureHodgeStructure V k) :
    (⨆ p : ℤ, H.component p (k - p)) = ⊤ := by
  obtain ⟨a, b, ha, hb⟩ := H.hodge.bounded
  apply top_unique
  rw [← ha, H.step_eq_iSup_components a]
  apply iSup_le
  intro r
  exact le_iSup (fun p : ℤ => H.component p (k - p)) r.val

/-- A component lies in the conjugate filtration at its second index. -/
theorem component_le_conj_step (H : RealPureHodgeStructure V k) (p q : ℤ) :
    H.component p q ≤ conjSubmodule (H.hodge.step q) := by
  by_cases h : p + q = k
  · rw [H.component_on_weight p q h]
    exact inf_le_right
  · rw [H.component_off_weight p q h]
    exact bot_le

/-- The Hodge components are independent, not merely pairwise disjoint. -/
theorem components_independent (H : RealPureHodgeStructure V k) :
    iSupIndep (fun p : ℤ => H.component p (k - p)) := by
  rw [iSupIndep_def]
  intro p
  have hfirst : Disjoint (H.component p (k - p)) (H.hodge.step (p + 1)) :=
    (H.step_component_disjoint p).symm
  have htotal : Disjoint (H.component p (k - p) ⊔ H.hodge.step (p + 1))
      (conjSubmodule (H.hodge.step (k - p + 1))) := by
    rw [sup_comm, ← H.step_split p]
    exact (H.opposed p).disjoint
  apply (hfirst.disjoint_sup_right_of_disjoint_sup_left htotal).mono_right
  apply iSup_le
  intro r
  apply iSup_le
  intro hr
  by_cases hpr : p < r
  · apply le_sup_of_le_left
    exact (H.component_le_step r (k - r)).trans (H.hodge.antitone (by omega))
  · apply le_sup_of_le_right
    apply (H.component_le_conj_step r (k - r)).trans
    exact Submodule.map_mono (H.hodge.antitone (by omega))

/-- The opposed-filtration presentation produces the actual internal Hodge decomposition. -/
theorem components_isInternal (H : RealPureHodgeStructure V k) :
    DirectSum.IsInternal (fun p : ℤ => H.component p (k - p)) := by
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨H.components_independent, H.iSup_components_eq_top⟩

/-- The internal Hodge decomposition as a bundled complex-linear equivalence. -/
def decompositionEquiv (H : RealPureHodgeStructure V k) :
    (⨁ p : ℤ, H.component p (k - p)) ≃ₗ[ℂ] Carrier V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) H.components_isInternal

@[simp] theorem decompositionEquiv_of (H : RealPureHodgeStructure V k) (p : ℤ)
    (x : H.component p (k - p)) :
    H.decompositionEquiv (DirectSum.of (fun r : ℤ => H.component r (k - r)) p x) =
      (x : Carrier V) := by
  change (DirectSum.coeLinearMap (fun r : ℤ => H.component r (k - r)))
    (DirectSum.of (fun r : ℤ => H.component r (k - r)) p x) = (x : Carrier V)
  exact DirectSum.coeLinearMap_of (fun r : ℤ => H.component r (k - r)) p x

/-- Boundedness of the filtration forces only finitely many nonzero Hodge components. -/
theorem components_finite_support (H : RealPureHodgeStructure V k) :
    {p : ℤ | H.component p (k - p) ≠ ⊥}.Finite := by
  obtain ⟨a, b, ha, hb⟩ := H.hodge.bounded
  apply (Set.finite_Icc (k - b) b).subset
  intro p hp
  constructor
  · by_contra h
    have hle : H.hodge.step (k - p) ≤ H.hodge.step b := H.hodge.antitone (by omega)
    have hbot : H.component p (k - p) ≤ ⊥ := by
      apply (H.component_le_conj_step p (k - p)).trans
      have heq : H.hodge.step (k - p) = ⊥ :=
        le_antisymm (by simpa [hb] using hle) bot_le
      rw [heq, conjSubmodule_bot]
    exact hp (le_antisymm hbot bot_le)
  · by_contra h
    have hle : H.hodge.step p ≤ H.hodge.step b := H.hodge.antitone (by omega)
    have hbot : H.component p (k - p) ≤ ⊥ := by
      simpa [hb] using (H.component_le_step p (k - p)).trans hle
    exact hp (le_antisymm hbot bot_le)

end CodexAIGC.MixedHodge.RealPureHodgeStructure






