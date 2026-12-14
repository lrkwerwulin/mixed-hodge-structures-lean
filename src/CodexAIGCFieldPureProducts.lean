import CodexAIGCFieldPureToMixed
import CodexAIGCFieldMixedProducts
import CodexAIGCFieldPureHodgeEquivalences

/-! Actual binary direct sums of pure structures and their Hodge sum maps. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K V U T : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T] {k : ℤ}

namespace FieldPureHodgeStructure
def product (H : FieldPureHodgeStructure K V k) (J : FieldPureHodgeStructure K U k) :
    FieldPureHodgeStructure K (V × U) k where
  hodge := FieldMixedHodgeStructure.productFiltration H.toMixed J.toMixed
  opposed := by
    intro p
    rw [FieldMixedHodgeStructure.productFiltration_conj_step]
    exact FieldMixedHodgeStructure.isCompl_comap_equiv
      (FieldMixedHodgeStructure.productComplexEquiv H.toMixed J.toMixed) _ _
      (FieldMixedHodgeStructure.submoduleProd_isCompl _ _ _ _ (H.opposed p) (J.opposed p))

@[simp] theorem product_hodge_step (H : FieldPureHodgeStructure K V k)
    (J : FieldPureHodgeStructure K U k) (p : ℤ) :
    (H.product J).hodge.step p = ((H.hodge.step p).prod (J.hodge.step p)).comap
      (TensorProduct.prodRight K ℂ ℂ V U).toLinearMap := rfl
end FieldPureHodgeStructure

namespace FieldPureHodgeMorphism
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ]
  [FiniteDimensional K V] [FiniteDimensional K U] [FiniteDimensional K T] in
theorem baseChange_coprod_apply (f : V →ₗ[K] T) (g : U →ₗ[K] T)
    (x : Carrier (K:=K) (V × U)) :
    (f.coprod g).baseChange ℂ x =
      f.baseChange ℂ ((TensorProduct.prodRight K ℂ ℂ V U) x).1 +
      g.baseChange ℂ ((TensorProduct.prodRight K ℂ ℂ V U) x).2 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    change z ⊗ₜ[K] (f v.1+g v.2) = z ⊗ₜ[K] f v.1 + z ⊗ₜ[K] g v.2
    exact TensorProduct.tmul_add _ _ _
  | add x y hx hy =>
    simp only [map_add,Prod.fst_add,Prod.snd_add,hx,hy]
    abel

def coprod {H : FieldPureHodgeStructure K V k} {J : FieldPureHodgeStructure K U k}
    {L : FieldPureHodgeStructure K T k}
    (f : FieldPureHodgeMorphism H L) (g : FieldPureHodgeMorphism J L) :
    FieldPureHodgeMorphism (H.product J) L where
  linear := f.linear.coprod g.linear
  preserves := by
    intro p y hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [baseChange_coprod_apply]
    exact (L.hodge.step p).add_mem (f.preserves_step p hx.1) (g.preserves_step p hx.2)
end FieldPureHodgeMorphism
end CodexAIGC.MixedHodge
