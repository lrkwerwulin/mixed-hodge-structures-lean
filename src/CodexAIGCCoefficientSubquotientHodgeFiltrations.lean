import CodexAIGCCoefficientPureCohomology
import CodexAIGCCoefficientHodgeStrictness

/-! Prepared, unverified exact original-complex Hodge filtrations on actual
coefficient kernels, cokernels, and cohomology. Flatness and strictness are
derived, and original coefficient torsion is retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CoefficientHodgeMorphism
variable {R V U T : Type*} [CommRing R] [Algebra R ℝ] [FaithfulSMul R ℝ]
  [Algebra R ℂ] [IsScalarTower R ℝ ℂ] [FaithfulSMul R ℂ] [IsNoetherianRing R]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]
  {A : CoefficientHodgeStructure R U} {H : CoefficientHodgeStructure R V}
  {B : CoefficientHodgeStructure R T}

theorem kernel_hodge_step (g : CoefficientHodgeMorphism H B) (p : ℤ) :
    (g.kernel.hodge.step p) = (H.hodge.step p).comap
      ((LinearMap.ker g.linear).subtype.baseChange ℂ) := by
  let j := (LinearMap.ker g.linear).subtype.baseChange ℂ
  have hj : Function.Injective j := Coefficient.baseChange_injective _ Subtype.val_injective
  have hs := g.kernelInclusion.strict_hodge_step p
  change (g.kernel.hodge.step p).map j = H.hodge.step p ⊓ LinearMap.range j at hs
  apply le_antisymm
  · intro x hx
    exact g.kernelInclusion.preserves_hodge p ⟨x,hx,rfl⟩
  · intro x hx
    have hy : j x ∈ (g.kernel.hodge.step p).map j := by
      rw [hs]
      exact ⟨hx,⟨x,rfl⟩⟩
    obtain ⟨z,hz,hzx⟩ := hy
    exact hj hzx ▸ hz

omit [FaithfulSMul R ℝ] [FaithfulSMul R ℂ] [IsNoetherianRing R] in
theorem cokernel_hodge_step (f : CoefficientHodgeMorphism A H) (p : ℤ) :
    f.cokernel.hodge.step p = (H.hodge.step p).map
      ((LinearMap.range f.linear).mkQ.baseChange ℂ) := by
  let q := (LinearMap.range f.linear).mkQ.baseChange ℂ
  have hq : LinearMap.range q = ⊤ := LinearMap.range_eq_top_of_surjective _
    (LinearMap.lTensor_surjective ℂ (LinearMap.range f.linear).mkQ_surjective)
  have hs := f.cokernelProjection.strict_hodge_step p
  change (H.hodge.step p).map q = f.cokernel.hodge.step p ⊓ LinearMap.range q at hs
  rw [hq,inf_top_eq] at hs
  exact hs.symm

theorem cohomologyOf_hodge_step (f : CoefficientHodgeMorphism A H)
    (g : CoefficientHodgeMorphism H B) (hzero : g.linear.comp f.linear = 0) (p : ℤ) :
    (cohomologyOf f g hzero).hodge.step p =
    ((H.hodge.step p).comap ((LinearMap.ker g.linear).subtype.baseChange ℂ)).map
      ((LinearMap.range (g.kernelLift f hzero).linear).mkQ.baseChange ℂ) := by
  exact ((g.kernelLift f hzero).cokernel_hodge_step p).trans
    (congrArg (fun P => P.map
      ((LinearMap.range (g.kernelLift f hzero).linear).mkQ.baseChange ℂ)) (g.kernel_hodge_step p))

end CodexAIGC.MixedHodge.CoefficientHodgeMorphism