import CodexAIGCGeneralComplexRealDescentEquiv
import CodexAIGCRealDescentMaps

/-! Canonical conjugation compatibility of effective real descent,
and recovery of a real carrier from a compatible complexification map. -/
noncomputable section
open scoped TensorProduct
universe u v
namespace CodexAIGC.MixedHodge.GeneralComplexRealDescent.Data
open RealComplexification
variable {U : Type u} [AddCommGroup U] [Module ℂ U]

theorem complexificationEquiv_conjugation (D : Data U) (x : Carrier D.fixedSubspace) :
    D.complexificationEquiv (conj x) = D.involution (D.complexificationEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a =>
    rw [conj_tmul, D.complexificationEquiv_tmul, D.complexificationEquiv_tmul,
      D.involution.map_smulₛₗ, a.property]
    rfl

variable (M : Type v) [AddCommGroup M] [Module ℝ M]

/-- Restriction to fixed vectors of a genuine complex-linear comparison
which intertwines the actual involutions. Tensor applications below derive
this compatibility, rather than supplying a fixed-tensor decomposition. -/
def fixedOfComplexificationEquiv (D : Data U) (e : Carrier M ≃ₗ[ℂ] U)
    (he : ∀ x, e (conj x) = D.involution (e x)) : M ≃ₗ[ℝ] D.fixedSubspace where
  toFun m := ⟨e (realEmbedding M m), by
    change D.involution (e (realEmbedding M m)) = e (realEmbedding M m)
    rw [← he, conj_realEmbedding]⟩
  invFun x := realProjection (e.symm (x : U))
  left_inv m := by simp
  right_inv x := by
    apply Subtype.ext
    change e (realEmbedding M (realProjection (e.symm (x : U)))) = (x : U)
    have hx : conj (e.symm (x : U)) = e.symm (x : U) := by
      apply e.injective
      rw [he, e.apply_symm_apply, x.property]
    simp only [realEmbedding_realProjection_of_conj_eq hx, e.apply_symm_apply]
  map_add' m n := by
    apply Subtype.ext
    change e (realEmbedding M (m+n)) = e (realEmbedding M m) + e (realEmbedding M n)
    rw [map_add,map_add]
  map_smul' r m := by
    apply Subtype.ext
    change e (realEmbedding M (r • m)) = (r : ℂ) • e (realEmbedding M m)
    rw [(realEmbedding M).map_smul]
    exact e.map_smul r (realEmbedding M m)

end CodexAIGC.MixedHodge.GeneralComplexRealDescent.Data