import CodexAIGCTensorWeightCanonicalComparison
import CodexAIGCTensorFiltrationMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open scoped TensorProduct DirectSum
variable {K V U V' U' : Type*} [Field K]
 [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
 [AddCommGroup V'] [Module K V'] [AddCommGroup U'] [Module K U']

def weightGradedMap (W : IncreasingFiltration K V) (W' : IncreasingFiltration K V')
    (f : V →ₗ[K] V') (hf : ∀ a, (W.step a).map f ≤ W'.step a) (a : ℤ) :
    W.Graded a →ₗ[K] W'.Graded a :=
  gradedMap (W.step a) (W.step (a-1)) (W'.step a) (W'.step (a-1)) f
    (fun x hx => hf a ⟨x,hx,rfl⟩) (fun x hx => hf (a-1) ⟨x,hx,rfl⟩)

theorem tensorPairGradedMap_natural
    (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (W' : IncreasingFiltration K V') (Z' : IncreasingFiltration K U')
    (f : V →ₗ[K] V') (g : U →ₗ[K] U')
    (hf : ∀ a, (W.step a).map f ≤ W'.step a)
    (hg : ∀ a, (Z.step a).map g ≤ Z'.step a)
    (a b m : ℤ) (hab : a+b=m) (t : W.Graded a ⊗[K] Z.Graded b) :
    weightGradedMap (W.tensorConvolution Z) (W'.tensorConvolution Z') (TensorProduct.map f g)
      (increasing_tensorConvolution_preserves W Z W' Z' f g hf hg) m
      (tensorPairGradedMap W Z a b m hab t) =
    tensorPairGradedMap W' Z' a b m hab
      (TensorProduct.map (weightGradedMap W W' f hf a) (weightGradedMap Z Z' g hg b) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    obtain ⟨x,rfl⟩ := (W.gradedDenominator a).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (Z.gradedDenominator b).mkQ_surjective y
    rw [tensorPairGradedMap_class]
    change gradedClass _ _ (numeratorMap _ _ (TensorProduct.map f g) _
      (tensorStepInclusion W Z a b m (by omega) (x ⊗ₜ[K] y))) = _
    change _ = tensorPairGradedMap W' Z' a b m hab
      ((W'.gradedDenominator a).mkQ (numeratorMap _ _ f _ x) ⊗ₜ[K]
       (Z'.gradedDenominator b).mkQ (numeratorMap _ _ g _ y))
    rw [tensorPairGradedMap_class]
    change gradedClass _ _ _ = gradedClass _ _ _
    congr 1

theorem tensorWeightGradedEquiv_natural
    (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (W' : IncreasingFiltration K V') (Z' : IncreasingFiltration K U')
    (f : V →ₗ[K] V') (g : U →ₗ[K] U')
    (hf : ∀ a, (W.step a).map f ≤ W'.step a)
    (hg : ∀ a, (Z.step a).map g ≤ Z'.step a) (m : ℤ) :
    (weightGradedMap (W.tensorConvolution Z) (W'.tensorConvolution Z') (TensorProduct.map f g)
      (increasing_tensorConvolution_preserves W Z W' Z' f g hf hg) m).comp
        (tensorWeightGradedEquiv W Z m).toLinearMap =
    (tensorWeightGradedEquiv W' Z' m).toLinearMap.comp
      (DirectSum.lmap (fun i : TensorWeightIndex m =>
        TensorProduct.map (weightGradedMap W W' f hf i.val.1)
          (weightGradedMap Z Z' g hg i.val.2))) := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro t
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of, DirectSum.lmap_of]
  rw [tensorWeightGradedEquiv_of, tensorWeightGradedEquiv_of]
  exact tensorPairGradedMap_natural W Z W' Z' f g hf hg _ _ m i.property t
end CodexAIGC.MixedHodge
