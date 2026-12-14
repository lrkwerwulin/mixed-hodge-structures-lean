import CodexAIGCCoefficientTateComponents

/-! Type (r,r) maps are exactly actual Hodge morphisms from the negative Tate twist. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTate
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

def TypePreserves (H : CoefficientHodgeStructure R V) (G : CoefficientHodgeStructure R U)
    (r : ℤ) (f : V →ₗ[R] U) : Prop :=
  ∀ d : ℤ × ℤ, (H.component d).map (f.baseChange ℂ) ≤ G.component (d.1+r,d.2+r)

def typeLinear (r : ℤ) (hR : Function.Injective (algebraMap R ℂ)) (f : V →ₗ[R] U) :
    (V ⊗[R] TateComplexLattice.Carrier R (-r)) →ₗ[R] U :=
  f.comp (basisEquiv (-r) hR).toLinearMap

omit [Module.Finite R U] in
theorem typeLinear_component_map (H : CoefficientHodgeStructure R V) (r : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) (f : V →ₗ[R] U) (d : ℤ × ℤ) :
    ((twist H (-r)).component d).map ((typeLinear r hR f).baseChange ℂ) =
      (H.component (d.1-r,d.2-r)).map (f.baseChange ℂ) := by
  rw [typeLinear, LinearMap.baseChange_comp, Submodule.map_comp]
  rw [show (basisEquiv (V := V) (-r) hR).toLinearMap.baseChange ℂ =
      ((basisEquiv (V := V) (-r) hR).baseChange R ℂ).toLinearMap from rfl,
    basisEquiv_baseChange, twist_component]
  rfl

/-- No common-weight or weight-descent assumption is needed for the type convention. -/
theorem typePreserves_iff_twist (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (r : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) (f : V →ₗ[R] U) :
    TypePreserves H G r f ↔
      ∀ d : ℤ × ℤ, ((twist H (-r)).component d).map
        ((typeLinear r hR f).baseChange ℂ) ≤ G.component d := by
  constructor
  · intro hf d
    rw [typeLinear_component_map]
    have h := hf (d.1-r,d.2-r)
    simpa only [Prod.fst, Prod.snd, sub_add_cancel, Prod.eta] using h
  · intro hf d
    have h := hf (d.1+r,d.2+r)
    rw [typeLinear_component_map] at h
    dsimp only at h
    have hd : (d.1+r-r,d.2+r-r) = d := by
      apply Prod.ext <;> omega
    rw [hd] at h
    exact h

def morphismOfType (H : CoefficientHodgeStructure R V) (G : CoefficientHodgeStructure R U)
    (r : ℤ) (hR : Function.Injective (algebraMap R ℂ)) (f : V →ₗ[R] U)
    (hf : TypePreserves H G r f) : CoefficientHodgeMorphism (twist H (-r)) G :=
  CoefficientHodgeMorphism.ofComponentMap (typeLinear r hR f)
    ((typePreserves_iff_twist H G r hR f).mp hf)

theorem typePreserves_iff_morphism (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (r : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) (f : V →ₗ[R] U) :
    TypePreserves H G r f ↔
      ∃ g : CoefficientHodgeMorphism (twist H (-r)) G, g.linear = typeLinear r hR f := by
  constructor
  · intro hf
    exact ⟨morphismOfType H G r hR f hf, rfl⟩
  · rintro ⟨g,hg⟩
    apply (typePreserves_iff_twist H G r hR f).mpr
    intro d
    rw [← hg]
    exact g.component_map_le d

end CodexAIGC.MixedHodge.CoefficientTate
