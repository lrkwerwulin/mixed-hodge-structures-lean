import CodexAIGCAlgebraTensorPair

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct
namespace CodexAIGC.QuotientTensorExt
variable {K A M G N : Type} [CommRing K] [AddCommGroup A] [Module K A]
  [AddCommMonoid M] [Module K M] [AddCommGroup G] [AddCommGroup N] [Module K N]

theorem ext (P : Submodule K (M × (A ⊗[ℤ] G))) :
    letI : AddCommGroup (M × (A ⊗[ℤ] G)) := Module.addCommMonoidToAddCommGroup K
    ∀ {u v : (M × (A ⊗[ℤ] G)) ⧸ P →ₗ[K] N},
      (∀ m a g, u (P.mkQ (m,a ⊗ₜ[ℤ] g)) = v (P.mkQ (m,a ⊗ₜ[ℤ] g))) → u = v := by
  letI : AddCommGroup (M × (A ⊗[ℤ] G)) := Module.addCommMonoidToAddCommGroup K
  intro u v h
  have he : u.comp P.mkQ = v.comp P.mkQ := by
    apply LinearMap.prod_ext
    · apply LinearMap.ext
      intro m
      simpa only [LinearMap.comp_apply,LinearMap.inl_apply,TensorProduct.zero_tmul] using h m 0 0
    · apply TensorProduct.AlgebraTensorModule.ext
      intro a g
      exact h 0 a g
  apply LinearMap.ext
  intro q
  obtain ⟨z,rfl⟩ := P.mkQ_surjective q
  exact LinearMap.congr_fun he z

end CodexAIGC.QuotientTensorExt
