import CodexAIGCSimplexBarycentricLinearMaps

/-! Actual affine barycentric maps preserve neighborhood-smooth singular
simplices by pulling back their genuine open extension domains. -/
noncomputable section
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

def ExtendedSimplex.barycentricDomain {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) : Opens (Fin (m+1) → ℝ) :=
  ⟨barycentricAmbientMap v ⁻¹' s.neighborhood,
    s.neighborhood.isOpen.preimage (barycentricAmbientMap v).continuous⟩

def ExtendedSimplex.barycentricDomainMap {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    s.barycentricDomain v → s.neighborhood :=
  fun x => ⟨barycentricAmbientMap v x,x.2⟩

lemma ExtendedSimplex.barycentricDomainMap_contMDiff {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    ContMDiff 𝓘(ℝ,Fin (m+1) → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) ∞
      (s.barycentricDomainMap v) := by
  apply (ContMDiff.subtypeVal_comp_iff s.neighborhood _).mp
  exact (barycentricAmbientMap v).contDiff.contMDiff.comp contMDiff_subtype_val

def ExtendedSimplex.barycentricPrecompose {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    ExtendedSimplex (M := M) I m where
  neighborhood := s.barycentricDomain v
  contains x := s.contains (barycentricSimplexMap v x)
  extension := s.extension ∘ s.barycentricDomainMap v
  smooth := s.smooth.comp (s.barycentricDomainMap_contMDiff v)

lemma ExtendedSimplex.barycentricPrecompose_continuousSimplex {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    (s.barycentricPrecompose v).continuousSimplex I =
      (s.continuousSimplex I).comp ⟨barycentricSimplexMap v,
        barycentricSimplexMap_continuous v⟩ := by
  ext x
  rfl

end CodexAIGC.MixedHodge.SmoothSingular
