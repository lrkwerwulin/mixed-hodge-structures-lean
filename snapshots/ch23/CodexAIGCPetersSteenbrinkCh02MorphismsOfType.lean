import CodexAIGCCoefficientTateTensorNormalization

/-! The unnumbered definition following (II–6), with the actual Tate
tensor in the domain and its original coefficient lattice retained. -/
noncomputable section
set_option autoImplicit false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

/-- A morphism V → U of type (r,r) is a genuine coefficient Hodge
morphism V(−r) → U, including the actual shifted domain lattice. -/
abbrev MorphismOfType (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (r : ℤ) :=
  CoefficientHodgeMorphism (CoefficientTate.twist H (-r)) G

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
