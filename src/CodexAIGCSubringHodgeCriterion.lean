import CodexAIGCSubringHodgeStructure

/-! The complete existence assertion of source Proposition 2.4, for an
actual subring R of the real numbers and its finite modules. -/
noncomputable section
namespace CodexAIGC.MixedHodge.SubringHodgeMorphism
variable {R : Subring ℝ} {V U : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : SubringHodgeStructure R V} {G : SubringHodgeStructure R U}

theorem exists_ofFiltered (k : ℤ) (hH : H.IsWeight k) (hG : G.IsWeight k)
    (f : V →ₗ[R] U) (hf : H.hodge.Preserves G.hodge (f.baseChange ℂ)) :
    ∃ φ : SubringHodgeMorphism H G,φ.linear=f :=
  ⟨ofFiltered k hH hG f hf,rfl⟩

end CodexAIGC.MixedHodge.SubringHodgeMorphism
