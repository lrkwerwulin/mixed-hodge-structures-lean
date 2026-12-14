import CodexAIGCRationalizedMixedTensorMorphisms
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
namespace TensorSubspaceMaps
variable {L M N M' N' : Type*} [Field L]
  [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
  [AddCommGroup M'] [Module L M'] [AddCommGroup N'] [Module L N']

theorem map_eq (P : Submodule L M) (Q : Submodule L N)
    (f : M →ₗ[L] M') (g : N →ₗ[L] N') :
    (tensorSubspace P Q).map (TensorProduct.map f g) =
      tensorSubspace (P.map f) (Q.map g) := by
  unfold tensorSubspace
  rw [TensorProduct.range_mapIncl, TensorProduct.range_mapIncl,
    Submodule.map_map₂, Submodule.map₂_map_map]
  congr 1
end TensorSubspaceMaps
end CodexAIGC.MixedHodge