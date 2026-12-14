import CodexAIGCCoefficientHodgeUniversal

/-! Prepared, unverified actual coefficient cohomology of Hodge morphisms.
The carrier is the original kernel modulo the actual incoming range.
Concentration in a single weight is proved by component formulas; it is
not imposed on the cohomology structure. Original coefficient torsion stays. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CoefficientHodgeMorphism
variable {R V U T : Type*} [CommRing R] [Algebra R ℝ] [FaithfulSMul R ℝ]
  [IsNoetherianRing R]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]
  {A : CoefficientHodgeStructure R U} {H : CoefficientHodgeStructure R V}
  {B : CoefficientHodgeStructure R T}

theorem kernel_isWeight (g : CoefficientHodgeMorphism H B) {k : ℤ}
    (hH : H.IsWeight k) : g.kernel.IsWeight k := by
  intro i hi
  change (((H.realHodge.component i).comap
    ((LinearMap.ker g.realify.linear).subtype.baseChange ℂ)).map _)=⊥
  rw [hH i hi,Submodule.comap_bot]
  have hinj : Function.Injective
      ((LinearMap.ker g.realify.linear).subtype.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  rw [LinearMap.ker_eq_bot.mpr hinj,Submodule.map_bot]

omit [FaithfulSMul R ℝ] [IsNoetherianRing R] in
theorem cokernel_isWeight (g : CoefficientHodgeMorphism A H) {k : ℤ}
    (hH : H.IsWeight k) : g.cokernel.IsWeight k := by
  intro i hi
  change (((H.realHodge.component i).map
    ((LinearMap.range g.realify.linear).mkQ.baseChange ℂ)).map _)=⊥
  rw [hH i hi,Submodule.map_bot,Submodule.map_bot]

def cohomologyOf (f : CoefficientHodgeMorphism A H) (g : CoefficientHodgeMorphism H B)
    (hzero : g.linear.comp f.linear = 0) : CoefficientHodgeStructure R
      ((LinearMap.ker g.linear) ⧸ LinearMap.range (g.kernelLift f hzero).linear) :=
  (g.kernelLift f hzero).cokernel

theorem cohomologyOf_isWeight (f : CoefficientHodgeMorphism A H)
    (g : CoefficientHodgeMorphism H B) (hzero : g.linear.comp f.linear = 0)
    {k : ℤ} (hH : H.IsWeight k) : (cohomologyOf f g hzero).IsWeight k :=
  (g.kernelLift f hzero).cokernel_isWeight (g.kernel_isWeight hH)

end CodexAIGC.MixedHodge.CoefficientHodgeMorphism