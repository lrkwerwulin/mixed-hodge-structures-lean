import CodexAIGCRealMultiweightTorus

/-! The full real-point action is natural in actual real Hodge morphisms;
its operators preserve all Hodge components. The real Weil operator is
the action of -i, with the source's inverse character convention. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

namespace RealHodgeStructure

def torusMorphism (H : RealHodgeStructure V) (z : ℂˣ) : RealHodgeMorphism H H where
  linear := (H.realHodgeTorusAction z).toLinearMap
  preserves := by
    intro i
    rintro y ⟨x,hx,rfl⟩
    have h := H.realHodgeTorusAction_component z i.1 i.2 ⟨x,hx⟩
    change ((H.realHodgeTorusAction z).toLinearMap.baseChange ℂ) x = _ at h
    rw [h]
    exact (H.component i).smul_mem _ hx

def realWeilEquiv (H : RealHodgeStructure V) : V ≃ₗ[ℝ] V :=
  H.realHodgeTorusAction HodgeTorus.imaginaryUnit⁻¹

theorem realWeilEquiv_component (H : RealHodgeStructure V) (p q : ℤ)
    (v : H.component (p,q)) : (H.realWeilEquiv.toLinearMap.baseChange ℂ) v =
      Complex.I^(p-q) • (v:Carrier V) := by
  rw [realWeilEquiv,H.realHodgeTorusAction_component]
  change ((Complex.I⁻¹)^(-p)*(star Complex.I⁻¹)^(-q)) • (v:Carrier V) = _
  have hs : star (Complex.I⁻¹)=Complex.I := by
    rw [Complex.inv_I,star_neg,show star Complex.I = -Complex.I from Complex.conj_I,neg_neg]
  rw [hs,inv_zpow,← zpow_neg,neg_neg,← zpow_add₀ Complex.I_ne_zero]
  rfl

theorem realHodgeTorusAction_i (H : RealHodgeStructure V) :
    H.realHodgeTorusAction HodgeTorus.imaginaryUnit=H.realWeilEquiv.symm := by
  change H.realHodgeTorusAction HodgeTorus.imaginaryUnit=
    (H.realHodgeTorusAction HodgeTorus.imaginaryUnit⁻¹)⁻¹
  rw [map_inv,inv_inv]

end RealHodgeStructure

namespace RealHodgeMorphism
variable {H : RealHodgeStructure V} {G : RealHodgeStructure U}

theorem torus_complex_naturality (f : RealHodgeMorphism H G) (z : ℂˣ) :
    (f.linear.baseChange ℂ).comp ((H.realHodgeTorusAction z).toLinearMap.baseChange ℂ) =
      ((G.realHodgeTorusAction z).toLinearMap.baseChange ℂ).comp (f.linear.baseChange ℂ) := by
  apply InternalFamily.linear_ext H.component H.internal
  intro i x
  have hx : f.linear.baseChange ℂ x ∈ G.component i := f.preserves i ⟨x,x.property,rfl⟩
  change f.linear.baseChange ℂ (((H.realHodgeTorusAction z).toLinearMap.baseChange ℂ) x) =
    ((G.realHodgeTorusAction z).toLinearMap.baseChange ℂ) (f.linear.baseChange ℂ x)
  rw [H.realHodgeTorusAction_component,map_smul]
  exact (G.realHodgeTorusAction_component z i.1 i.2 ⟨f.linear.baseChange ℂ x,hx⟩).symm

theorem torus_naturality (f : RealHodgeMorphism H G) (z : ℂˣ) :
    f.linear.comp (H.realHodgeTorusAction z).toLinearMap =
      (G.realHodgeTorusAction z).toLinearMap.comp f.linear := by
  have hc : (f.linear.comp (H.realHodgeTorusAction z).toLinearMap).baseChange ℂ =
      ((G.realHodgeTorusAction z).toLinearMap.comp f.linear).baseChange ℂ := by
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp]
    exact f.torus_complex_naturality z
  have h := congrArg (fun g : Carrier V →ₗ[ℂ] Carrier U => descentLinear g) hc
  simpa only [descentLinear_baseChange_map] using h

theorem realWeil_naturality (f : RealHodgeMorphism H G) :
    f.linear.comp H.realWeilEquiv.toLinearMap=G.realWeilEquiv.toLinearMap.comp f.linear :=
  f.torus_naturality HodgeTorus.imaginaryUnit⁻¹

end RealHodgeMorphism
end CodexAIGC.MixedHodge
