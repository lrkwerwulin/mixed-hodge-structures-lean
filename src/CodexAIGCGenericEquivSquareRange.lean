import CodexAIGCGenericStableMaps

noncomputable section
namespace CodexAIGC.MixedHodge
variable {K A B A' B' : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']

theorem range_map_of_equiv_square (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (f : A →ₗ[K] B) (g : A' →ₗ[K] B')
    (h : eB.toLinearMap.comp f = g.comp eA.toLinearMap) :
    (LinearMap.range f).map eB.toLinearMap = LinearMap.range g := by
  apply le_antisymm
  · rintro y ⟨z,⟨x,rfl⟩,rfl⟩
    exact ⟨eA x,(LinearMap.congr_fun h x).symm⟩
  · rintro y ⟨x,rfl⟩
    refine ⟨f (eA.symm x),⟨eA.symm x,rfl⟩,?_⟩
    have hx := LinearMap.congr_fun h (eA.symm x)
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] using hx

end CodexAIGC.MixedHodge