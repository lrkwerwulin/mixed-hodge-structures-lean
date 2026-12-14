import CodexAIGCTensorFiltrationMaps
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {K V U V' U' : Type*} [Field K]
 [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
 [AddCommGroup V'] [Module K V'] [AddCommGroup U'] [Module K U']
theorem tensorSubspace_map_eq (P : Submodule K V) (Q : Submodule K U)
    (f : V →ₗ[K] V') (g : U →ₗ[K] U') :
    (tensorSubspace P Q).map (TensorProduct.map f g) = tensorSubspace (P.map f) (Q.map g) := by
  apply le_antisymm
  · exact tensorSubspace_map_preserves P Q (P.map f) (Q.map g) f g le_rfl le_rfl
  · rintro z ⟨t,rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp [tensorSubspace]
    | tmul x y =>
      obtain ⟨a,ha,he⟩ := x.property
      obtain ⟨b,hb,hj⟩ := y.property
      refine ⟨TensorProduct.mapIncl P Q ((⟨a,ha⟩ : P) ⊗ₜ[K] (⟨b,hb⟩ : Q)),
        ⟨_,rfl⟩,?_⟩
      simp only [TensorProduct.mapIncl,TensorProduct.map_tmul,Submodule.coe_subtype,he,hj]
    | add x y hx hy =>
      simpa only [map_add] using Submodule.add_mem _ hx hy
theorem tensorConvolution_map_eq (F : DecreasingFiltration K V)
    (G : DecreasingFiltration K U) (f : V →ₗ[K] V') (g : U →ₗ[K] U') (p : ℤ) :
    ((F.tensorConvolution G).step p).map (TensorProduct.map f g) =
      ⨆ r : ℤ, tensorSubspace ((F.step r).map f) ((G.step (p-r)).map g) := by
  change (⨆ r : ℤ, tensorSubspace (F.step r) (G.step (p-r))).map _ = _
  simp only [Submodule.map_iSup,tensorSubspace_map_eq]
end CodexAIGC.MixedHodge
