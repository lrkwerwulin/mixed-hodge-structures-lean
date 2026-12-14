import CodexAIGCSimplicialCochainAssignments

/-! Linear scalar evaluations on actual simplices induce genuine native
cochains. Their coboundary is the signed sum over the actual faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Opposite
open scoped BigOperators Simplicial
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable {R : Type} [CommRing R] (S : SSet.{0}) (n : ℕ)

def simplexAssignmentLinear {V : Type} [AddCommGroup V] [Module R V]
    (L : ∀ _ : S.obj (op (SimplexCategory.mk n)), V →ₗ[R] R) :
    V →ₗ[R] (S.obj (op (SimplexCategory.mk n)) → R) where
  toFun v σ := L σ v
  map_add' x y := by funext σ; exact map_add (L σ) x y
  map_smul' c x := by funext σ; exact map_smul (L σ) c x

def simplexCochainLinear {V : Type} [AddCommGroup V] [Module R V]
    (L : ∀ _ : S.obj (op (SimplexCategory.mk n)), V →ₗ[R] R) :
    V →ₗ[R] Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n) :=
  (assignmentCochainLinear S n).comp (simplexAssignmentLinear S n L)

@[simp] lemma simplexCochainLinear_generator {V : Type}
    [AddCommGroup V] [Module R V]
    (L : ∀ _ : S.obj (op (SimplexCategory.mk n)), V →ₗ[R] R)
    (v : V) (σ : S.obj (op (SimplexCategory.mk n))) :
    simplexCochainLinear S n L v (simplexGenerator S n σ) = L σ v :=
  assignmentCochain_generator S n _ σ

lemma assignmentCochain_coboundary
    (u : S.obj (op (SimplexCategory.mk n)) → R)
    (σ : S.obj (op (SimplexCategory.mk (n+1)))) :
    (((S.chainComplex (ModuleCat.of R R)).d (n+1) n).hom.dualMap
      (assignmentCochain S n u)) (simplexGenerator S (n+1) σ) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • u (S.δ i σ) := by
  have h := SSet.ιChainComplex_d S (ModuleCat.of R R) σ
  have he := congrArg (fun f : ModuleCat.of R R ⟶
    (S.chainComplex (ModuleCat.of R R)).X n => (assignmentCochain S n u) (f.hom 1)) h
  have hsum :
      (((S.chainComplex (ModuleCat.of R R)).d (n+1) n).hom.dualMap
        (assignmentCochain S n u)) (simplexGenerator S (n+1) σ) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val •
        assignmentCochain S n u (simplexGenerator S n (S.δ i σ)) := by
    simpa only [LinearMap.dualMap_apply,simplexGenerator,ModuleCat.hom_comp,
      LinearMap.comp_apply,ModuleCat.hom_sum,LinearMap.sum_apply,
      ModuleCat.hom_zsmul,LinearMap.smul_apply,map_sum,map_zsmul] using! he
  simpa only [assignmentCochain_generator] using hsum

end CodexAIGC.MixedHodge.NativeSingularCochains
