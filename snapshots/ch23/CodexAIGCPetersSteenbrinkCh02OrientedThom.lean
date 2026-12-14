import CodexAIGCPetersSteenbrinkCh02AnalyticSupports
import CodexAIGCContinuousSingularCochainPresheaf
import CodexAIGCSimplicialCochainAssignments

/-! The topological normalization of the integral Thom class in 2.38.
A positive transverse cube is triangulated by ordering its real
coordinates, in the order Re z₁, Im z₁, Re z₂, Im z₂, and so on. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Ch04 ContinuousSingular NativeSingularCochains

abbrev OrientationCube (n : ℕ) := {x : Fin n → ℝ // ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1}

private def simplexCubeCoordinate (n : ℕ) (σ : Equiv.Perm (Fin n))
    (t : stdSimplex ℝ (Fin (n+1))) (j : Fin n) : ℝ :=
  ∑ a : Fin (n+1), (if (σ.symm j).val < a.val then 1 else -1) * t.val a

/-- One of the ordered simplices of the real cube. Its a-th vertex is
obtained by moving the first a coordinates in the order σ from −1 to 1. -/
def orientedCubeSimplex (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    C(stdSimplex ℝ (Fin (n+1)), OrientationCube n) :=
  ⟨fun t => ⟨simplexCubeCoordinate n σ t, by sorry⟩, by sorry⟩

variable {X : AnalyticManifold} (Z : ClosedAnalyticSupport X) (d : ℕ)

/-- A transverse test cube at a smooth point of the support. In the
actual holomorphic chart the support is cut out by the given normal
coordinates, and a real cube uses the standard complex orientation. -/
structure TransverseThomCube where
  center : X.space
  chart : Chart X
  center_in_chart : center ∈ chart.val.source
  center_on_support : center ∈ Z.carrier
  normal : Fin d ↪ Fin X.dimension
  support_equations : ∀ y ∈ chart.val.source, y ∈ Z.carrier ↔
    ∀ j, chart.val y (normal j) = chart.val center (normal j)
  radius : ℝ
  radius_pos : 0 < radius
  embedding : C(OrientationCube (2*d), X.space)
  in_chart : ∀ t, embedding t ∈ chart.val.source
  tangent_coordinates : ∀ t i, i ∉ Set.range normal →
    chart.val (embedding t) i = chart.val center i
  normal_coordinates : ∀ (t : OrientationCube (2*d)) (j : Fin d),
    chart.val (embedding t) (normal j) = chart.val center (normal j) +
      (radius : ℂ) * ((t.val ⟨2*j.val, by omega⟩ : ℝ) +
        Complex.I * ((t.val ⟨2*j.val+1, by omega⟩ : ℝ) : ℂ))

def complementInclusion : (Opens.toTopCat X.space).obj Z.complement ⟶ X.space :=
  Opens.inclusion' Z.complement

/-- Genuine integral relative singular chains of (X,X∖Z). -/
def relativeSupportChains : ChainComplex (ModuleCat ℤ) ℕ :=
  cokernel ((continuousChainFunctor ℤ).map (complementInclusion Z))

abbrev IntegralThomCohomology :=
  (dualChainCochainComplex (relativeSupportChains Z)).homology (2*d)

private def absoluteCubeChain (B : TransverseThomCube Z d) :
    ((continuousChainFunctor ℤ).obj X.space).X (2*d) :=
  ∑ σ : Equiv.Perm (Fin (2*d)), (Equiv.Perm.sign σ : ℤ) •
    simplexGenerator (R := ℤ) (TopCat.toSSet.obj X.space) (2*d)
      ((TopCat.toSSetObjEquiv X.space (op (SimplexCategory.mk (2*d)))).symm
        (B.embedding.comp (orientedCubeSimplex (2*d) σ)))

/-- The actual relative chain image of the oriented cube. -/
def relativeCubeChain (B : TransverseThomCube Z d) : (relativeSupportChains Z).X (2*d) :=
  ((cokernel.π ((continuousChainFunctor ℤ).map (complementInclusion Z))).f (2*d)).hom
    (absoluteCubeChain Z d B)

/-- Evaluation of a relative cohomology class on the cube is fixed by
evaluation of its relative cocycle on the actual triangulation. -/
theorem exists_thomCubeEvaluation (B : TransverseThomCube Z d) :
    ∃! L : IntegralThomCohomology Z d →ₗ[ℤ] ℤ,
      let C := dualChainCochainComplex (relativeSupportChains Z)
      ∀ a : C.cycles (2*d), L (C.homologyπ (2*d) a) =
        (show Module.Dual ℤ ((relativeSupportChains Z).X (2*d)) from C.iCycles (2*d) a)
          (relativeCubeChain Z d B) := by
  sorry

def thomCubeEvaluation (B : TransverseThomCube Z d) :=
  Classical.choose (exists_thomCubeEvaluation Z d B)

/-- A Thom class takes value one on every positively oriented transverse cube. -/
def IsOrientedIntegralThom (τ : IntegralThomCohomology Z d) : Prop :=
  ∀ B : TransverseThomCube Z d, thomCubeEvaluation Z d B τ = 1

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
