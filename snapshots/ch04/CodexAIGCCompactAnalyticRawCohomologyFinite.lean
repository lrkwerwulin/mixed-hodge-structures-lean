import CodexAIGCCompactRetractFiniteConvexCover
import CodexAIGCFiniteConvexOpenCohomology
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Finite generation of the actual raw continuous singular cohomology of
a compact analytic manifold. The proof uses the sealed actual Euclidean
neighborhood retract, a finite convex open cover, and the actual cohomology
pullback along the restricted retraction. No projective hypothesis is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.ContinuousSingular
open MixedHodge.PetersSteenbrink.Ch04

theorem compactAnalytic_continuousCochain_homology_finite
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (X : AnalyticManifold) [CompactSpace X.space] (k : ℕ) :
    Module.Finite R
      (((continuousCochainFunctor R).obj (op (TopCat.of X.space))).homology k) := by
  obtain ⟨d, K, ⟨e⟩, t, V, hKW, hV, hconv, ρ, hρ⟩ :=
    CodexAIGC.CompactRetractFiniteConvexCover.analytic_finite_convex_cover_retract X
  let U : t → Opens (EuclideanSpace ℝ (Fin d)) := fun i => ⟨V i, hV i⟩
  let O : Opens (EuclideanSpace ℝ (Fin d)) := ⟨⋃ i, V i, isOpen_iUnion hV⟩
  have hO : O = ⨆ i, U i := by
    ext x
    simp [O, U]
  letI : Module.Finite R
      (((continuousCochainFunctor R).obj (op (TopCat.of O))).homology k) := by
    rw [hO]
    exact finiteConvexOpenUnion_continuousCochain_homology_finite R U hconv k
  let i : TopCat.of K ⟶ TopCat.of O :=
    TopCat.ofHom ⟨Set.inclusion hKW, continuous_inclusion hKW⟩
  let r : TopCat.of O ⟶ TopCat.of K := TopCat.ofHom ρ
  have hir : i ≫ r = 𝟙 (TopCat.of K) := by
    apply ConcreteCategory.hom_ext
    intro x
    change ρ (Set.inclusion hKW x) = x
    exact hρ x
  letI : Module.Finite R
      (((continuousCochainFunctor R).obj (op (TopCat.of K))).homology k) :=
    continuousCochainHomology_retract_finite R i r hir k
  exact continuousCochainHomology_retract_finite R
    (TopCat.ofHom ⟨e, e.continuous_toFun⟩)
    (TopCat.ofHom ⟨e.symm, e.continuous_invFun⟩) (by
      apply ConcreteCategory.hom_ext
      intro x
      change e.symm (e x) = x
      exact e.symm_apply_apply x) k

theorem compactAnalytic_integralContinuousCochain_homology_finite
    (X : AnalyticManifold) [CompactSpace X.space] (k : ℕ) :
    Module.Finite ℤ
      (((continuousCochainFunctor ℤ).obj (op (TopCat.of X.space))).homology k) :=
  compactAnalytic_continuousCochain_homology_finite ℤ X k

end CodexAIGC.MixedHodge.ContinuousSingular

#print axioms CodexAIGC.MixedHodge.ContinuousSingular.compactAnalytic_continuousCochain_homology_finite
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.compactAnalytic_integralContinuousCochain_homology_finite
