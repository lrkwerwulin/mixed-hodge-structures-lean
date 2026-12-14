import CodexAIGCCoefficientHodgeSubquotients

/-! Unbundled kernel and cokernel universal properties for actual finite-dimensional real multiweight
Hodge morphisms. All filtration preservation uses the actual scalar extension. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.CoefficientHodgeMorphism

open RealComplexification

variable {R : Type*} [CommRing R] [Algebra R ℝ] [FaithfulSMul R ℝ] [IsNoetherianRing R]
variable {U V V' W : Type*}
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup V'] [Module R V'] [Module.Finite R V']
  [AddCommGroup W] [Module R W] [Module.Finite R W]
  {A : CoefficientHodgeStructure R U} {H : CoefficientHodgeStructure R V}
  {H' : CoefficientHodgeStructure R V'} {B : CoefficientHodgeStructure R W}

/-- The lift into the actual real kernel, with induced-component preservation. -/
def kernelLift (f : CoefficientHodgeMorphism H H') (g : CoefficientHodgeMorphism A H)
    (hzero : f.linear.comp g.linear = 0) : CoefficientHodgeMorphism A f.kernel := by
  let l : U →ₗ[R] LinearMap.ker f.linear :=
    g.linear.codRestrict (LinearMap.ker f.linear) (fun x => by
      change f.linear (g.linear x) = 0
      exact congrArg (fun t : U →ₗ[R] V' => t x) hzero)
  have hfac : (LinearMap.ker f.linear).subtype.comp l = g.linear := rfl
  refine { linear := l, preserves := ?_ }
  intro i
  rintro y ⟨x, hx, rfl⟩
  have hi : ((LinearMap.ker f.linear).subtype.baseChange ℝ).baseChange ℂ
      ((l.baseChange ℝ).baseChange ℂ x)∈H.realHodge.component i := by
    have hc := congrArg (fun t => (t.baseChange ℝ).baseChange ℂ) hfac
    simp only [LinearMap.baseChange_comp] at hc
    change ((((LinearMap.ker f.linear).subtype.baseChange ℝ).baseChange ℂ).comp
      ((l.baseChange ℝ).baseChange ℂ)) x∈H.realHodge.component i
    rw [hc]
    exact g.preserves i ⟨x,hx,rfl⟩
  have hj : Function.Injective (f.kernelInclusion.realify.linear.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _
      (Coefficient.baseChange_injective (K:=ℝ) _ Subtype.val_injective)
  obtain ⟨z,hz,he⟩ := f.kernelInclusion.realify.lift_component i
    ⟨(l.baseChange ℝ).baseChange ℂ x,rfl⟩ hi
  exact hj he ▸ hz
theorem kernelLift_factorization_linear (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    f.kernelInclusion.linear.comp (f.kernelLift g hzero).linear = g.linear := rfl

theorem kernelLift_factorization (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    comp f.kernelInclusion (f.kernelLift g hzero) = g :=
  linear_ext (f.kernelLift_factorization_linear g hzero)

theorem kernelLift_unique_linear (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0)
    (lift : CoefficientHodgeMorphism A f.kernel)
    (hfac : f.kernelInclusion.linear.comp lift.linear = g.linear) :
    lift.linear = (f.kernelLift g hzero).linear := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (lift.linear x : V) = g.linear x
  exact congrArg (fun t : U →ₗ[R] V => t x) hfac

theorem kernelLift_unique (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0)
    (lift : CoefficientHodgeMorphism A f.kernel)
    (hfac : comp f.kernelInclusion lift = g) : lift = f.kernelLift g hzero := by
  apply linear_ext
  exact f.kernelLift_unique_linear g hzero lift (congrArg CoefficientHodgeMorphism.linear hfac)

theorem kernel_existsUnique (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    ∃! lift : CoefficientHodgeMorphism A f.kernel, comp f.kernelInclusion lift = g := by
  refine ⟨f.kernelLift g hzero, f.kernelLift_factorization g hzero, ?_⟩
  intro lift hfac
  exact f.kernelLift_unique g hzero lift hfac

/-- Descent from the actual real cokernel, with quotient-component preservation. -/
def cokernelDesc (f : CoefficientHodgeMorphism H H') (g : CoefficientHodgeMorphism H' B)
    (hzero : g.linear.comp f.linear = 0) : CoefficientHodgeMorphism f.cokernel B := by
  have hk : LinearMap.range f.linear ≤ LinearMap.ker g.linear := by
    rintro y ⟨x, rfl⟩
    change g.linear (f.linear x) = 0
    exact congrArg (fun t : V →ₗ[R] W => t x) hzero
  let l : (V' ⧸ LinearMap.range f.linear) →ₗ[R] W :=
    (LinearMap.range f.linear).liftQ g.linear hk
  have hfac : l.comp (LinearMap.range f.linear).mkQ = g.linear :=
    Submodule.liftQ_mkQ _ _ _
  refine { linear := l, preserves := ?_ }
  intro i
  rintro y ⟨x, hx, rfl⟩
  have hs : Function.Surjective (f.cokernelProjection.realify.linear.baseChange ℂ) :=
    LinearMap.baseChange_surjective ℂ
      (LinearMap.baseChange_surjective ℝ (LinearMap.range f.linear).mkQ_surjective)
  obtain ⟨z,hz,hzx⟩ := f.cokernelProjection.realify.lift_component i (hs x) hx
  rw [←hzx]
  have hc := congrArg (fun t => (t.baseChange ℝ).baseChange ℂ) hfac
  simp only [LinearMap.baseChange_comp] at hc
  change (((l.baseChange ℝ).baseChange ℂ).comp
    (((LinearMap.range f.linear).mkQ.baseChange ℝ).baseChange ℂ)) z∈B.realHodge.component i
  rw [hc]
  exact g.preserves i ⟨z,hz,rfl⟩
omit [FaithfulSMul R ℝ] [IsNoetherianRing R] in
theorem cokernelDesc_factorization_linear (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    (f.cokernelDesc g hzero).linear.comp f.cokernelProjection.linear = g.linear :=
  Submodule.liftQ_mkQ _ _ _

omit [FaithfulSMul R ℝ] [IsNoetherianRing R] in
theorem cokernelDesc_factorization (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    comp (f.cokernelDesc g hzero) f.cokernelProjection = g :=
  linear_ext (f.cokernelDesc_factorization_linear g hzero)

omit [FaithfulSMul R ℝ] [IsNoetherianRing R] in
theorem cokernelDesc_unique_linear (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0)
    (desc : CoefficientHodgeMorphism f.cokernel B)
    (hfac : desc.linear.comp f.cokernelProjection.linear = g.linear) :
    desc.linear = (f.cokernelDesc g hzero).linear := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (LinearMap.range f.linear).mkQ_surjective x
  exact (congrArg (fun t : V' →ₗ[R] W => t v) hfac).trans
    (congrArg (fun t : V' →ₗ[R] W => t v)
      (f.cokernelDesc_factorization_linear g hzero)).symm

omit [FaithfulSMul R ℝ] [IsNoetherianRing R] in
theorem cokernelDesc_unique (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0)
    (desc : CoefficientHodgeMorphism f.cokernel B)
    (hfac : comp desc f.cokernelProjection = g) : desc = f.cokernelDesc g hzero := by
  apply linear_ext
  exact f.cokernelDesc_unique_linear g hzero desc (congrArg CoefficientHodgeMorphism.linear hfac)

omit [FaithfulSMul R ℝ] [IsNoetherianRing R] in
theorem cokernel_existsUnique (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    ∃! desc : CoefficientHodgeMorphism f.cokernel B, comp desc f.cokernelProjection = g := by
  refine ⟨f.cokernelDesc g hzero, f.cokernelDesc_factorization g hzero, ?_⟩
  intro desc hfac
  exact f.cokernelDesc_unique g hzero desc hfac

end CodexAIGC.MixedHodge.CoefficientHodgeMorphism
