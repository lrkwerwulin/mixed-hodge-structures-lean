import CodexAIGCHardLefschetzGroupExistence
import CodexAIGCHardLefschetzGroupUniqueness

/-! The genuine existence and uniqueness statement with the original
degreewise Cartan condition. No lowering operator or Lie homomorphism
is part of the hard Lefschetz input. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
open PolynomialModel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

omit [FiniteDimensional ℝ V] in
theorem cartan_derivative_of_degreewise (G : HardLefschetzOperator D L)
    (ρ : RealSl2Group →* Module.End ℝ V)
    (h : ∀ k : ℤ, ∀ x : D k, HasDerivAt
      (fun t : ℝ => ρ (cartanGroupCurve t) (x : V)) ((k : ℝ) • (x : V)) 0)
    (x : V) : HasDerivAt (fun t : ℝ => ρ (cartanGroupCurve t) x) (G.cartan x) 0 := by
  apply linearCurve_hasDerivAt_of_span (fun t => ρ (cartanGroupCurve t)) G.cartan
    (⋃ k : ℤ, (D k : Set V))
  · simpa only [Submodule.span_iUnion, Submodule.span_eq] using
      G.internal.submodule_iSup_eq_top
  · intro v hv
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    simpa only [G.cartan_apply_degree k ⟨v, hk⟩] using h k ⟨v, hk⟩

theorem existsUnique_groupRepresentation (G : HardLefschetzOperator D L) :
    ∃! ρ : RealSl2Group →* Module.End ℝ V,
      (∀ x : V, HasDerivAt (fun t : ℝ => ρ (lowerUnipotent t) x) (L x) 0) ∧
      (∀ k : ℤ, ∀ x : D k, HasDerivAt
        (fun t : ℝ => ρ (cartanGroupCurve t) (x : V)) ((k : ℝ) • (x : V)) 0) := by
  refine ⟨G.groupRepresentation,
    ⟨G.groupRepresentation_lower_hasDerivAt, G.groupRepresentation_degree_hasDerivAt⟩, ?_⟩
  intro ρ hρ
  exact G.groupRepresentation_unique ρ G.groupRepresentation
    hρ.1 G.groupRepresentation_lower_hasDerivAt
    (G.cartan_derivative_of_degreewise ρ hρ.2) G.groupRepresentation_cartan_hasDerivAt

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
