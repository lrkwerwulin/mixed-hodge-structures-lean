import CodexAIGCSimplicialCochainLinearLift
import CodexAIGCNativeChainDualCochains

/-! A general lifting helper: actual linear simplex evaluations satisfying
the signed-face differential identity induce a native cochain map. The
identity must subsequently be proved for the particular integration data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite
open scoped BigOperators Simplicial
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable {R : Type} [CommRing R] (S : SSet.{0}) (C : CochainComplex (ModuleCat.{0} R) ℕ)

def simplexEvaluationCochainMap
    (L : ∀ n, ∀ _ : S.obj (op (SimplexCategory.mk n)), C.X n →ₗ[R] R)
    (hL : ∀ n (α : C.X n) (σ : S.obj (op (SimplexCategory.mk (n+1)))),
      L (n+1) σ ((C.d n (n+1)).hom α) =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • L n (S.δ i σ) α) :
    C ⟶ dualChainCochainComplex (S.chainComplex (ModuleCat.of R R)) :=
  CochainComplex.ofHom
    (fun n => ModuleCat.ofHom (X := C.X n)
      (Y := Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n))
      (simplexCochainLinear S n (L n))) (by
        intro n
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro α
        apply simplicialCochain_ext S (n+1)
        intro σ
        change ((((S.chainComplex (ModuleCat.of R R)).d (n+1) n).hom.dualMap
          (assignmentCochain S n (fun τ => L n τ α))) (simplexGenerator S (n+1) σ)) =
            (simplexCochainLinear S (n+1) (L (n+1)) ((C.d n (n+1)).hom α))
              (simplexGenerator S (n+1) σ)
        rw [assignmentCochain_coboundary,simplexCochainLinear_generator]
        exact (hL n α σ).symm)

lemma simplexEvaluationCochainMap_generator
    (L : ∀ n, ∀ _ : S.obj (op (SimplexCategory.mk n)), C.X n →ₗ[R] R)
    (hL : ∀ n (α : C.X n) (σ : S.obj (op (SimplexCategory.mk (n+1)))),
      L (n+1) σ ((C.d n (n+1)).hom α) =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • L n (S.δ i σ) α)
    (n : ℕ) (α : C.X n) (σ : S.obj (op (SimplexCategory.mk n))) :
    (let φ : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n) :=
      ((simplexEvaluationCochainMap S C L hL).f n).hom α;
      φ (simplexGenerator S n σ)) = L n σ α :=
  simplexCochainLinear_generator S n (L n) α σ

end CodexAIGC.MixedHodge.NativeSingularCochains
