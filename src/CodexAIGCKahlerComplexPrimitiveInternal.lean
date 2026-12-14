import CodexAIGCKahlerComplexPrimitiveRestriction

/-! Genuine internal decompositions inside stable Hodge components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge

section RelativeInternal
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]

theorem relativeSubmodules_internal (A : ι → Submodule K V) (D : Submodule K V)
    (hA : iSupIndep A) (hAD : ∀ i,A i ≤ D) (hspan : (⨆ i,A i)=D) :
    DirectSum.IsInternal (fun i => (A i).comap D.subtype) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · let e : Submodule K D ≃o Set.Iic D := D.mapIic
    suffices (e ∘ fun i => (A i).comap D.subtype) = fun i => ⟨A i,hAD i⟩ by
      rw [← iSupIndep_map_orderIso_iff e,this]
      exact .of_coe_Iic_comp hA
    ext i x
    change x ∈ ((A i).comap D.subtype).map D.subtype ↔ x ∈ A i
    rw [Submodule.map_comap_subtype,inf_of_le_right (hAD i)]
  · apply Submodule.map_injective_of_injective (show Function.Injective D.subtype from Subtype.val_injective)
    rw [Submodule.map_iSup,Submodule.map_top,Submodule.range_subtype]
    simp_rw [Submodule.map_comap_subtype,inf_of_le_right (hAD _)]
    exact hspan
end RelativeInternal

namespace KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem complexPrimitive_hodge_layers_internal (b : PairedFrame n M) (k : ℕ) (p : ℤ) :
    let D := ((framePureHodgeStructure b).toFieldPure.exteriorPower (k+2)).component p
      (((k+2:ℕ):ℤ)-p)
    DirectSum.IsInternal (fun r : primitiveLayerIndex n (k+2) =>
      (D ⊓ complexPrimitiveLayerInDegree b (k+2) r).comap D.subtype) := by
  classical
  intro D
  apply relativeSubmodules_internal
  · exact (complexPrimitiveLayers_internal b (k+2)).submodule_iSupIndep.mono (fun _ => inf_le_right)
  · intro r
    exact inf_le_left
  · exact complexPrimitive_hodge_layers_span b k p

end KahlerCovectorOperators
end CodexAIGC.MixedHodge