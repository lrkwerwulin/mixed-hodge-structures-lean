import CodexAIGCSmoothSingularZeroCochainFunctions
import CodexAIGCSimplicialCochainLinearLift

/-! Native dual cocycles are characterized by the genuine signed face
formula. In degree zero the point-function dictionary gives equality of
the two endpoints of every actual smooth one-simplex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators Simplicial Manifold ContDiff
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable {R : Type} [CommRing R] (S : SSet.{0}) (n : ℕ)

lemma simplicialCochain_coboundary_generator
    (φ : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n))
    (σ : S.obj (op (SimplexCategory.mk (n+1)))) :
    (((S.chainComplex (ModuleCat.of R R)).d (n+1) n).hom.dualMap φ)
        (simplexGenerator S (n+1) σ) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • φ (simplexGenerator S n (S.δ i σ)) := by
  have hφ : assignmentCochain S n (fun τ => φ (simplexGenerator S n τ)) = φ :=
    (simplicialCochainAssignmentEquiv S n).left_inv φ
  calc
    _ = (((S.chainComplex (ModuleCat.of R R)).d (n+1) n).hom.dualMap
        (assignmentCochain S n (fun τ => φ (simplexGenerator S n τ))))
          (simplexGenerator S (n+1) σ) :=
      congrArg (fun ψ => (((S.chainComplex (ModuleCat.of R R)).d (n+1) n).hom.dualMap ψ)
        (simplexGenerator S (n+1) σ)) hφ.symm
    _ = _ := assignmentCochain_coboundary S n _ σ

lemma simplicialCochain_coboundary_zero_iff
    (φ : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n)) :
    ((S.chainComplex (ModuleCat.of R R)).d (n+1) n).hom.dualMap φ = 0 ↔
      ∀ σ : S.obj (op (SimplexCategory.mk (n+1))),
        (∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • φ (simplexGenerator S n (S.δ i σ))) = 0 := by
  constructor
  · intro h σ
    have hs := congrArg
      (fun ψ : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X (n+1)) =>
        ψ (simplexGenerator S (n+1) σ)) h
    rw [simplicialCochain_coboundary_generator,LinearMap.zero_apply] at hs
    exact hs
  · intro h
    apply simplicialCochain_ext S (n+1)
    intro σ
    rw [simplicialCochain_coboundary_generator,LinearMap.zero_apply]
    exact h σ

lemma simplicialZeroCochain_coboundary_zero_iff
    (φ : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X 0)) :
    ((S.chainComplex (ModuleCat.of R R)).d 1 0).hom.dualMap φ = 0 ↔
      ∀ σ : S.obj (op (SimplexCategory.mk 1)),
        φ (simplexGenerator S 0 (S.δ (0 : Fin 2) σ)) =
          φ (simplexGenerator S 0 (S.δ (1 : Fin 2) σ)) := by
  rw [simplicialCochain_coboundary_zero_iff]
  constructor <;> intro h σ <;>
    simpa [Fin.sum_univ_two,←sub_eq_add_neg,sub_eq_zero] using! h σ

end CodexAIGC.MixedHodge.NativeSingularCochains

namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

lemma smoothSingularZeroCochain_cocycle_iff_endpoints
    (φ : Module.Dual ℝ (((smoothSingularSet (M := M) I).chainComplex
      (ModuleCat.of ℝ ℝ)).X 0)) :
    (((smoothSingularSet (M := M) I).chainComplex
      (ModuleCat.of ℝ ℝ)).d 1 0).hom.dualMap φ = 0 ↔
      ∀ σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1)),
        smoothSingularZeroCochainEquiv I φ (smoothSingularVertex σ 1) =
          smoothSingularZeroCochainEquiv I φ (smoothSingularVertex σ 0) := by
  rw [simplicialZeroCochain_coboundary_zero_iff]
  constructor <;> intro h σ
  all_goals
    have h0 : φ (simplexGenerator (smoothSingularSet I) 0
        ((smoothSingularSet I).δ (0 : Fin 2) σ)) =
        smoothSingularZeroCochainEquiv I φ (smoothSingularVertex σ 1) := by
      rw [←smoothSingularZeroCochainEquiv_vertex,
        smoothSingularVertex_delta_zero]
    have h1 : φ (simplexGenerator (smoothSingularSet I) 0
        ((smoothSingularSet I).δ (1 : Fin 2) σ)) =
        smoothSingularZeroCochainEquiv I φ (smoothSingularVertex σ 0) := by
      rw [←smoothSingularZeroCochainEquiv_vertex,
        smoothSingularVertex_delta_one]
    simpa only [h0,h1] using h σ

end CodexAIGC.MixedHodge.SmoothSingular
