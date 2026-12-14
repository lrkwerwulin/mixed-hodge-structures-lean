import CodexAIGCRealDescentMaps
import Mathlib.Algebra.DirectSum.LinearMap

/-! Internal decompositions of conjugation-stable complex subspaces descend
to internal decompositions of the original real vector space. -/
noncomputable section
namespace CodexAIGC.MixedHodge.RealComplexification
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]

theorem realDescent_isInternal (D : ι → Submodule ℂ (Carrier V))
    (hD : DirectSum.IsInternal D) (hconj : ∀ i,conjSubmodule (D i)=D i) :
    DirectSum.IsInternal (fun i => realDescent (D i)) := by
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
  constructor
  · rw [iSupIndep_def]
    intro i
    have hdis : Disjoint (D i) (⨆ j,⨆ (_ : j≠i),D j) :=
      hD.submodule_iSupIndep i
    have hdisR : Disjoint ((D i).restrictScalars ℝ)
        ((⨆ j,⨆ (_ : j≠i),D j).restrictScalars ℝ) := by
      have heq : D i ⊓ (⨆ j,⨆ (_ : j≠i),D j)=⊥ := disjoint_iff.mp hdis
      rw [disjoint_iff,← Submodule.restrictScalars_inf, heq]
      simp
    have hsum : (⨆ j,⨆ (_ : j≠i),realDescent (D j)).map (realEmbedding V) ≤
        (⨆ j,⨆ (_ : j≠i),D j).restrictScalars ℝ := by
      rw [Submodule.map_iSup,Submodule.restrictScalars_iSup]
      refine iSup_le fun j => ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hj => ?_
      apply le_iSup_of_le j
      rw [Submodule.restrictScalars_iSup]
      exact le_iSup_of_le hj (Submodule.map_comap_le _ _)
    apply Submodule.disjoint_def.mpr
    intro x hx hxsum
    apply realEmbedding_injective
    change realEmbedding V x=realEmbedding V 0
    rw [map_zero]
    exact Submodule.disjoint_def.mp hdisR _ hx (hsum ⟨x,hxsum,rfl⟩)
  · apply top_unique
    intro v hv
    have hsum : (⨆ i,(D i).restrictScalars ℝ).map realProjection ≤
        ⨆ i,realDescent (D i) := by
      rw [Submodule.map_iSup]
      refine iSup_le fun i => ?_
      rintro y ⟨x,hx,rfl⟩
      exact le_iSup (fun j => realDescent (D j)) i
        (realProjection_mem_realDescent (D i) (hconj i) hx)
    apply hsum
    refine ⟨realEmbedding V v,?_,realProjection_embedding v⟩
    rw [← Submodule.restrictScalars_iSup,hD.submodule_iSup_eq_top]
    trivial

end CodexAIGC.MixedHodge.RealComplexification
