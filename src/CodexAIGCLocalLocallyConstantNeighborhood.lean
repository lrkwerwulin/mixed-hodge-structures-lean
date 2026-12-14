import CodexAIGCLocalClosedZeroRestriction

/-! Every genuine locally constant section is constant on an actual open
neighborhood. This supplies the explicit constant-germ dictionary. -/
noncomputable section
open TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E]

lemma locallyConstant_constant_neighborhood (U : Opens E) (f : LocallyConstant U ℝ)
    (x : E) (hx : x ∈ U) :
    ∃ V : Opens E, ∃ hVU : V ≤ U, x ∈ V ∧
      locallyConstantRestriction hVU f = LocallyConstant.const V (f ⟨x, hx⟩) := by
  let V : Opens E := ⟨Subtype.val '' {y : U | f y = f ⟨x, hx⟩},
    U.isOpen.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber _)⟩
  have hVU : V ≤ U := by
    rintro y ⟨z, _, rfl⟩
    exact z.property
  refine ⟨V, hVU, ⟨⟨x, hx⟩, rfl, rfl⟩, ?_⟩
  apply LocallyConstant.ext
  intro y
  obtain ⟨z, hz, hzy⟩ := y.property
  change f ⟨y.val, hVU y.property⟩ = f ⟨x, hx⟩
  have hsub : (⟨y.val, hVU y.property⟩ : U) = z := Subtype.ext hzy.symm
  rw [hsub]
  exact hz

end CodexAIGC.MixedHodge.LocalDifferentialForms
