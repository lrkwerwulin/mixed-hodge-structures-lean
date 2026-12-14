import CodexAIGCLocallyZeroContinuousCochains
import CodexAIGCSimplicialCochainAssignments

/-! Actual small-cochain restriction kernels are characterized by vanishing
on actual small simplices; locally zero cochains are exactly those whose
simplex evaluations vanish in some open neighborhood of every point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Opposite HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains NativeModuleCochainSubcomplex
variable {M : Type} [TopologicalSpace M] {J : Type} (U : J → Opens M) (n : ℕ)

lemma smallContinuousSingularCochainRestriction_generator
    (φ : Module.Dual ℝ ((continuousSingularChainComplex (M := M)).X n))
    (σ : (smallContinuousSingularSet (M := M) U).obj (op (SimplexCategory.mk n))) :
    ((smallContinuousSingularChainInclusion U).f n).hom.dualMap φ
        (simplexGenerator (smallContinuousSingularSet U) n σ) =
      φ (simplexGenerator (TopCat.toSSet.obj (TopCat.of M)) n σ.1) := by
  change φ (((smallContinuousSingularChainInclusion U).f n)
    (simplexGenerator (smallContinuousSingularSet U) n σ)) = _
  exact congrArg φ (ConcreteCategory.congr_hom
    (smallContinuousSingularChainInclusion_generator U σ) (1 : ℝ))

lemma smallContinuousSingularCochainKernel_iff
    (φ : Module.Dual ℝ ((continuousSingularChainComplex (M := M)).X n)) :
    φ ∈ kernelTerms (smallContinuousSingularCochainRestriction U) n ↔
      ∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)),
       IsCoverSmall U (op (SimplexCategory.mk n)) σ →
          φ (simplexGenerator (TopCat.toSSet.obj (TopCat.of M)) n σ) = 0 := by
  constructor
  · intro hφ σ hσ
    change ((smallContinuousSingularChainInclusion U).f n).hom.dualMap φ = 0 at hφ
    have hz := congrArg
      (fun ψ : Module.Dual ℝ ((smallContinuousSingularChainComplex U).X n) =>
        ψ (simplexGenerator (smallContinuousSingularSet U) n ⟨σ,hσ⟩)) hφ
    simpa only [smallContinuousSingularCochainRestriction_generator,LinearMap.zero_apply] using hz
  · intro hφ
    change ((smallContinuousSingularChainInclusion U).f n).hom.dualMap φ = 0
    apply simplicialCochain_ext (smallContinuousSingularSet U) n
    intro σ
    exact (smallContinuousSingularCochainRestriction_generator U n φ σ).trans
      (hφ σ.1 σ.2)

lemma locallyZeroContinuousCochain_iff_simplex_neighborhoods
    (φ : Module.Dual ℝ ((continuousSingularChainComplex (M := M)).X n)) :
   IsLocallyZeroContinuousCochain n φ ↔
      ∀ p : M, ∃ V : Opens M, p ∈ V ∧
        ∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)),
          (∀ x : stdSimplex ℝ (Fin (n+1)),
            (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n)) σ) x ∈ V) →
          φ (simplexGenerator (TopCat.toSSet.obj (TopCat.of M)) n σ) = 0 := by
  classical
  constructor
  · rintro ⟨K,V,hV,hφ⟩ p
    obtain ⟨k,hk⟩ := hV p
    refine ⟨V k,hk,?_⟩
    intro σ hσ
    exact (smallContinuousSingularCochainKernel_iff V n φ).mp hφ σ ⟨k,hσ⟩
  · intro hp
    let V : M → Opens M := fun p => Classical.choose (hp p)
    refine ⟨M,V,?_,?_⟩
    · intro p
      exact ⟨p,(Classical.choose_spec (hp p)).1⟩
    · apply (smallContinuousSingularCochainKernel_iff V n φ).mpr
      intro σ hσ
      obtain ⟨p,hpσ⟩ := hσ
      exact (Classical.choose_spec (hp p)).2 σ hpσ

end CodexAIGC.MixedHodge.ContinuousSingular
