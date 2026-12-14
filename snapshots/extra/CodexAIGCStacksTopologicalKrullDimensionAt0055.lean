import Mathlib.Topology.KrullDimension

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AxiomMath/Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b.
StacksFrontier/Topology/Dimension/Krull.lean
SHA-256 1558616593d201f2260ef2082ad7cf13d2903efa81911cae4583a482ab8462d0
-/

noncomputable section
set_option autoImplicit false

open TopologicalSpace Topology

namespace CodexAIGC.Stacks.AffineModules

/-- Stacks 0055 (4). The dimension at a point is the least of the
Krull dimensions of its open neighborhoods. -/
def topologicalKrullDimAt (X : Type*) [TopologicalSpace X] (x : X) : WithBot ℕ∞ :=
  ⨅ U : {U : Set X // x ∈ U ∧ IsOpen U}, topologicalKrullDim (↥U.val)

theorem topologicalKrullDimAt_isLeast {X : Type*} [TopologicalSpace X] (x : X) :
    IsLeast
      {d : WithBot ℕ∞ | ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ d = topologicalKrullDim (↥U)}
      (topologicalKrullDimAt X x) := by
  let f : {U : Set X // x ∈ U ∧ IsOpen U} → WithBot ℕ∞ :=
    fun U => topologicalKrullDim (↥U.val)
  letI : Nonempty {U : Set X // x ∈ U ∧ IsOpen U} :=
    ⟨⟨Set.univ, Set.mem_univ x, isOpen_univ⟩⟩
  obtain ⟨i, hi⟩ := ciInf_mem f
  refine ⟨⟨i.val, i.prop.1, i.prop.2, by simpa [topologicalKrullDimAt, f] using hi.symm⟩, ?_⟩
  rintro d ⟨U, hxU, hU, rfl⟩
  exact iInf_le f ⟨U, hxU, hU⟩

theorem topologicalKrullDimAt_le_topologicalKrullDim {X : Type*} [TopologicalSpace X] (x : X) :
    topologicalKrullDimAt X x ≤ topologicalKrullDim X :=
  ((topologicalKrullDimAt_isLeast x).2 ⟨Set.univ, Set.mem_univ x, isOpen_univ, rfl⟩).trans
    (topologicalKrullDim_subspace_le X Set.univ)

theorem topologicalKrullDimAt_le_of_isEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) (x : X) :
    topologicalKrullDimAt X x ≤ topologicalKrullDimAt Y (f x) := by
  refine le_iInf fun V => iInf_le_of_le ⟨f ⁻¹' V.1, V.2.1, V.2.2.preimage hf.continuous⟩ ?_
  let r : (f ⁻¹' V.1) → V.1 := fun z => ⟨f z.1, z.2⟩
  exact _root_.IsInducing.topologicalKrullDim_le (IsInducing.subtypeVal.of_comp_iff.mp
    (hf.isInducing.comp .subtypeVal) : IsInducing r)

theorem topologicalKrullDimAt_eq_of_isOpenEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) (x : X) :
    topologicalKrullDimAt Y (f x) = topologicalKrullDimAt X x := by
  refine le_antisymm
    (le_iInf fun U => iInf_le_of_le ⟨f '' U.1, ⟨x, U.2.1, rfl⟩, hf.isOpenMap _ U.2.2⟩ ?_)
    (topologicalKrullDimAt_le_of_isEmbedding hf.isEmbedding x)
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (hf.isEmbedding.homeomorphImage U.1).isHomeomorph).ge

end CodexAIGC.Stacks.AffineModules

#print axioms CodexAIGC.Stacks.AffineModules.topologicalKrullDimAt
#print axioms CodexAIGC.Stacks.AffineModules.topologicalKrullDimAt_isLeast
#print axioms CodexAIGC.Stacks.AffineModules.topologicalKrullDimAt_le_topologicalKrullDim
#print axioms CodexAIGC.Stacks.AffineModules.topologicalKrullDimAt_le_of_isEmbedding
#print axioms CodexAIGC.Stacks.AffineModules.topologicalKrullDimAt_eq_of_isOpenEmbedding
