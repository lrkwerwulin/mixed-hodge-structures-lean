import CodexAIGCFieldTensorPowerFiltration
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Genuine basis-defined homogeneous subspaces. Prepared for compilation. -/
noncomputable section
namespace CodexAIGC.MixedHodge
variable {K M I J : Type*} [Field K] [AddCommGroup M] [Module K M] [DecidableEq J]

def basisGroupedSubspace (b : Module.Basis I K M) (wt : I → J) (p : J) : Submodule K M :=
  Submodule.span K (b '' {i | wt i = p})

omit [DecidableEq J] in
theorem basisGroupedSubspaces_span (b : Module.Basis I K M) (wt : I → J) :
    (⨆ p, basisGroupedSubspace b wt p) = ⊤ := by
  apply top_unique
  rw [← b.span_eq, Submodule.span_le]
  rintro x ⟨i,rfl⟩
  exact (le_iSup (basisGroupedSubspace b wt) (wt i))
    (Submodule.subset_span ⟨i,rfl,rfl⟩)

omit [DecidableEq J] in
theorem basisGroupedSubspaces_independent (b : Module.Basis I K M) (wt : I → J) :
    iSupIndep (basisGroupedSubspace b wt) := by
  rw [iSupIndep_def]
  intro p
  have hd : Disjoint (basisGroupedSubspace b wt p)
      (Submodule.span K (b '' {i | wt i ≠ p})) := by
    apply b.linearIndependent.disjoint_span_image
    exact Set.disjoint_left.mpr (fun i hi hn => hn hi)
  apply hd.mono_right
  apply iSup_le
  intro q
  apply iSup_le
  intro hq
  apply Submodule.span_mono
  apply Set.image_mono
  intro i hi
  exact fun hp => hq (hi.symm.trans hp)

theorem basisGroupedSubspaces_internal (b : Module.Basis I K M) (wt : I → J) :
    DirectSum.IsInternal (basisGroupedSubspace b wt) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (basisGroupedSubspaces_independent b wt) (basisGroupedSubspaces_span b wt)

/-- An actual independent decomposition containing all basis vectors in their
assigned component is exactly the basis-defined decomposition. -/
theorem basisGroupedSubspace_eq_of_mem (b : Module.Basis I K M) (wt : I → J)
    (A : J → Submodule K M) (hA : iSupIndep A) (hb : ∀ i, b i ∈ A (wt i)) (p : J) :
    basisGroupedSubspace b wt p = A p := by
  have hle : ∀ q, basisGroupedSubspace b wt q ≤ A q := by
    intro q
    apply Submodule.span_le.mpr
    rintro x ⟨i,hi,rfl⟩
    rw [← hi]
    exact hb i
  exact PiTensorFamilies.family_eq_of_le_of_span A (basisGroupedSubspace b wt) hA
    hle (basisGroupedSubspaces_span b wt) p
end CodexAIGC.MixedHodge