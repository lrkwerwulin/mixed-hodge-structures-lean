import CodexAIGCLocallyZeroSmoothCochains
import CodexAIGCSimplicialCochainAssignments

/-! Actual small-cochain restriction kernels are characterized by vanishing
on actual small simplices; locally zero cochains are exactly those whose
simplex evaluations vanish in some open neighborhood of every point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Opposite HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains NativeModuleCochainSubcomplex
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J : Type} (U : J → Opens M) (n : ℕ)

lemma smallSmoothSingularCochainRestriction_generator
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := M) I).X n))
    (σ : (smallSmoothSingularSet (M := M) I U).obj (op (SimplexCategory.mk n))) :
    ((smallSmoothSingularChainInclusion I U).f n).hom.dualMap φ
        (simplexGenerator (smallSmoothSingularSet I U) n σ) =
      φ (simplexGenerator (smoothSingularSet I) n σ.1) := by
  change φ (((smallSmoothSingularChainInclusion I U).f n)
    (simplexGenerator (smallSmoothSingularSet I U) n σ)) = _
  exact congrArg φ (ConcreteCategory.congr_hom
    (smallSmoothSingularChainInclusion_generator I U σ) (1 : ℝ))

lemma smallSmoothSingularCochainKernel_iff
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := M) I).X n)) :
    φ ∈ kernelTerms (smallSmoothSingularCochainRestriction I U) n ↔
      ∀ σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)),
        IsCoverSmall I U (op (SimplexCategory.mk n)) σ →
          φ (simplexGenerator (smoothSingularSet I) n σ) = 0 := by
  constructor
  · intro hφ σ hσ
    change ((smallSmoothSingularChainInclusion I U).f n).hom.dualMap φ = 0 at hφ
    have hz := congrArg
      (fun ψ : Module.Dual ℝ ((smallSmoothSingularChainComplex I U).X n) =>
        ψ (simplexGenerator (smallSmoothSingularSet I U) n ⟨σ,hσ⟩)) hφ
    simpa only [smallSmoothSingularCochainRestriction_generator,LinearMap.zero_apply] using hz
  · intro hφ
    change ((smallSmoothSingularChainInclusion I U).f n).hom.dualMap φ = 0
    apply simplicialCochain_ext (smallSmoothSingularSet I U) n
    intro σ
    exact (smallSmoothSingularCochainRestriction_generator I U n φ σ).trans
      (hφ σ.1 σ.2)

lemma locallyZeroSmoothCochain_iff_simplex_neighborhoods
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := M) I).X n)) :
    IsLocallyZeroSmoothCochain I n φ ↔
      ∀ p : M, ∃ V : Opens M, p ∈ V ∧
        ∀ σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)),
          (∀ x : stdSimplex ℝ (Fin (n+1)),
            (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n)) σ.1) x ∈ V) →
          φ (simplexGenerator (smoothSingularSet I) n σ) = 0 := by
  classical
  constructor
  · rintro ⟨K,V,hV,hφ⟩ p
    obtain ⟨k,hk⟩ := hV p
    refine ⟨V k,hk,?_⟩
    intro σ hσ
    exact (smallSmoothSingularCochainKernel_iff I V n φ).mp hφ σ ⟨k,hσ⟩
  · intro hp
    let V : M → Opens M := fun p => Classical.choose (hp p)
    refine ⟨M,V,?_,?_⟩
    · intro p
      exact ⟨p,(Classical.choose_spec (hp p)).1⟩
    · apply (smallSmoothSingularCochainKernel_iff I V n φ).mpr
      intro σ hσ
      obtain ⟨p,hpσ⟩ := hσ
      exact (Classical.choose_spec (hp p)).2 σ hpσ

end CodexAIGC.MixedHodge.SmoothSingular
