import CodexAIGCFieldPureDecomposition
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Algebra.DirectSum.LinearMap

/-! A genuine coefficient-field Hodge decomposition and its equivalence with opposed filtrations. -/
noncomputable section

namespace CodexAIGC.MixedHodge
open FieldComplexification

variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {k : ℤ}

/-- The decomposition presentation retains the original coefficient-field vector space. -/
structure FieldHodgeDecomposition (K V : Type*) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (weight : ℤ) where
  component : ℤ → Submodule ℂ (Carrier (K:=K) V)
  internal : DirectSum.IsInternal component
  conjugate : ∀ p : ℤ, conjSubmodule (component p) = component (weight - p)

namespace FieldHodgeDecomposition

theorem independent (D : FieldHodgeDecomposition K V k) : iSupIndep D.component :=
  D.internal.submodule_iSupIndep

/-- Finiteness is proved from the internal decomposition and finite dimensionality. -/
theorem finite_support (D : FieldHodgeDecomposition K V k) :
    {p : ℤ | D.component p ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep D.independent

/-- The decreasing Hodge filtration attached to a decomposition. -/
def step (D : FieldHodgeDecomposition K V k) (p : ℤ) : Submodule ℂ (Carrier (K:=K) V) :=
  ⨆ r : ℤ, ⨆ (_ : p ≤ r), D.component r

theorem component_le_step (D : FieldHodgeDecomposition K V k) {p r : ℤ} (h : p ≤ r) :
    D.component r ≤ D.step p := le_iSup_of_le r (le_iSup_of_le h le_rfl)

def hodge (D : FieldHodgeDecomposition K V k) : DecreasingFiltration ℂ (Carrier (K:=K) V) where
  step := D.step
  antitone := by
    intro p q hpq
    apply iSup_le
    intro r
    apply iSup_le
    intro hqr
    exact D.component_le_step (hpq.trans hqr)
  bounded := by
    obtain ⟨a, ha⟩ := D.finite_support.bddBelow
    obtain ⟨b, hb⟩ := D.finite_support.bddAbove
    refine ⟨a, b + 1, ?_, ?_⟩
    · apply top_unique
      rw [← D.internal.submodule_iSup_eq_top]
      apply iSup_le
      intro r
      by_cases hr : D.component r = ⊥
      · rw [hr]
        exact bot_le
      · exact D.component_le_step (ha hr)
    · apply le_antisymm _ bot_le
      apply iSup_le
      intro r
      apply iSup_le
      intro hbr
      have hr : D.component r = ⊥ := by
        by_contra hn
        have := hb hn
        omega
      rw [hr]

/-- Conjugation converts an upper tail into the complementary lower tail. -/
theorem conjugate_step (D : FieldHodgeDecomposition K V k) (p : ℤ) :
    conjSubmodule (D.step (k - p + 1)) =
      ⨆ r : ℤ, ⨆ (_ : r < p), D.component r := by
  simp only [step, conjSubmodule_iSup, D.conjugate]
  apply le_antisymm
  · apply iSup_le
    intro r
    apply iSup_le
    intro hr
    exact le_iSup_of_le (k - r) (le_iSup_of_le (by omega) le_rfl)
  · apply iSup_le
    intro r
    apply iSup_le
    intro hr
    have hi : k - (k - r) = r := by omega
    have hle : k - p + 1 ≤ k - r := by omega
    exact le_iSup_of_le (k - r) (le_iSup_of_le hle (by rw [hi]))

/-- Opposedness is a theorem, not an assumption in the decomposition presentation. -/
theorem opposed (D : FieldHodgeDecomposition K V k) : IsFieldPure k D.hodge := by
  intro p
  change IsCompl (D.step p) (conjSubmodule (D.step (k - p + 1)))
  rw [D.conjugate_step p]
  constructor
  · exact D.independent.disjoint_biSup_biSup (s := {r : ℤ | p ≤ r})
      (t := {r : ℤ | r < p}) (Set.disjoint_left.mpr (by
        intro r hr hs
        change p ≤ r at hr
        change r < p at hs
        omega))
  · rw [codisjoint_iff]
    apply top_unique
    rw [← D.internal.submodule_iSup_eq_top]
    apply iSup_le
    intro r
    by_cases hr : p ≤ r
    · exact le_sup_of_le_left (D.component_le_step hr)
    · exact le_sup_of_le_right (le_iSup_of_le r (le_iSup_of_le (by omega) le_rfl))

def toPure (D : FieldHodgeDecomposition K V k) : FieldPureHodgeStructure K V k where
  hodge := D.hodge
  opposed := D.opposed

theorem step_split (D : FieldHodgeDecomposition K V k) (p : ℤ) :
    D.step p = D.component p ⊔ D.step (p + 1) := by
  apply le_antisymm
  · apply iSup_le
    intro r
    apply iSup_le
    intro hr
    by_cases heq : r = p
    · rw [heq]
      exact le_sup_left
    · exact le_sup_of_le_right (D.component_le_step (by omega))
  · apply sup_le
    · exact D.component_le_step le_rfl
    · apply iSup_le
      intro r
      apply iSup_le
      intro hr
      exact D.component_le_step (by omega)

/-- Recover the original component from the resulting opposed filtration. -/
@[simp] theorem toPure_component (D : FieldHodgeDecomposition K V k) (p : ℤ) :
    D.toPure.component p (k - p) = D.component p := by
  rw [D.toPure.component_on_weight p (k - p) (by omega)]
  change D.step p ⊓ conjSubmodule (D.step (k - p)) = D.component p
  have hle : D.component p ≤ conjSubmodule (D.step (k - p)) := by
    have h := D.conjugate_step (p + 1)
    have hi : k - (p + 1) + 1 = k - p := by omega
    rw [hi] at h
    rw [h]
    exact le_iSup_of_le p (le_iSup_of_le (by omega) le_rfl)
  rw [D.step_split p, sup_inf_assoc_of_le _ hle]
  have hdis := D.toPure.successor_opposed p
  change IsCompl (D.step (p + 1)) (conjSubmodule (D.step (k - p))) at hdis
  rw [hdis.inf_eq_bot, sup_bot_eq]

/-- Turn the filtration-derived internal components into the decomposition presentation. -/
def ofPure (H : FieldPureHodgeStructure K V k) : FieldHodgeDecomposition K V k where
  component p := H.component p (k - p)
  internal := H.components_isInternal
  conjugate := by
    intro p
    have hi : k - (k - p) = p := by omega
    simpa only [hi] using H.conj_component p (k - p)

/-- The forward/backward correspondence recovers all filtration steps. -/
@[simp] theorem ofPure_toPure_step (H : FieldPureHodgeStructure K V k) (p : ℤ) :
    (ofPure H).toPure.hodge.step p = H.hodge.step p := by
  change (⨆ r : ℤ, ⨆ (_ : p ≤ r), H.component r (k - r)) = H.hodge.step p
  simpa only [iSup_subtype] using (H.step_eq_iSup_components p).symm

/-- The backward/forward correspondence recovers all decomposition components. -/
@[simp] theorem toPure_ofPure_component (D : FieldHodgeDecomposition K V k) (p : ℤ) :
    (ofPure D.toPure).component p = D.component p := D.toPure_component p

end FieldHodgeDecomposition
end CodexAIGC.MixedHodge

