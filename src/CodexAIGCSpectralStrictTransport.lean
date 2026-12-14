import CodexAIGCSpectralPageDifferentials
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
section Transport
variable {K A B A' B' : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
theorem strict_transport (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (f : A →ₗ[K] B) (g : A' →ₗ[K] B')
    (hNat : eB.toLinearMap.comp f=g.comp eA.toLinearMap)
    (P : Submodule K A) (Q : Submodule K B) (P' : Submodule K A') (Q' : Submodule K B')
    (hP : P.map eA.toLinearMap=P') (hQ : Q.map eB.toLinearMap=Q')
    (hStrict : P'.map g=LinearMap.range g ⊓ Q') :
    P.map f=LinearMap.range f ⊓ Q := by
  have hRange : (LinearMap.range f).map eB.toLinearMap=LinearMap.range g := by
    rw [← LinearMap.range_comp,hNat,LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.mpr eA.surjective
  apply Submodule.map_injective_of_injective eB.injective
  rw [Submodule.map_inf _ eB.injective,hRange,hQ]
  rw [← Submodule.map_comp,hNat,Submodule.map_comp,hP,hStrict]
end Transport
namespace FilteredRationalCochainComplex
open Complexification
variable (C : FilteredRationalCochainComplex)

theorem complexified_differential_direct_strict (r : ℕ)
    (h : ∀ a n p : ℤ, ((C.pageDirectHodge r a n).step p).map
      ((C.spectralDifferential r a n).baseChange ℂ)=
        LinearMap.range ((C.spectralDifferential r a n).baseChange ℂ) ⊓
          (C.pageDirectHodge r (a-(r:ℤ)) (n+1)).step p) : ∀ a n p : ℤ,
    ((C.toComplexBifiltered.pageDirectFiltration r a n).step p).map
      (C.toComplexBifiltered.toWeightedCochainComplex.spectralDifferential r a n)=
        LinearMap.range (C.toComplexBifiltered.toWeightedCochainComplex.spectralDifferential r a n) ⊓
          (C.toComplexBifiltered.pageDirectFiltration r (a-(r:ℤ)) (n+1)).step p := by
  intro a n p
  exact strict_transport (C.complexifiedPageEquiv r a n)
    (C.complexifiedPageEquiv r (a-(r:ℤ)) (n+1)) _ _
    (C.complexifiedPageEquiv_differential r a n) _ _ _ _
    (C.complexifiedPageEquiv_directFiltration r a n p)
    (C.complexifiedPageEquiv_directFiltration r (a-(r:ℤ)) (n+1) p) (h a n p)

end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge
