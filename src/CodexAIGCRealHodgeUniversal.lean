import CodexAIGCRealHodgeSubquotients

/-! Unbundled kernel and cokernel universal properties for actual finite-dimensional real multiweight
Hodge morphisms. All filtration preservation uses the actual scalar extension. -/

noncomputable section

namespace CodexAIGC.MixedHodge.RealHodgeMorphism

open RealComplexification

variable {U V V' W : Type*}
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {A : RealHodgeStructure U} {H : RealHodgeStructure V}
  {H' : RealHodgeStructure V'} {B : RealHodgeStructure W}

/-- The lift into the actual real kernel, with induced-component preservation. -/
def kernelLift (f : RealHodgeMorphism H H') (g : RealHodgeMorphism A H)
    (hzero : f.linear.comp g.linear = 0) : RealHodgeMorphism A f.kernel := by
  let l : U →ₗ[ℝ] LinearMap.ker f.linear :=
    g.linear.codRestrict (LinearMap.ker f.linear) (fun x => by
      change f.linear (g.linear x) = 0
      exact congrArg (fun t : U →ₗ[ℝ] V' => t x) hzero)
  have hfac : (LinearMap.ker f.linear).subtype.comp l = g.linear := rfl
  refine { linear := l, preserves := ?_ }
  intro i
  rintro y ⟨x, hx, rfl⟩
  change ((LinearMap.ker f.linear).subtype.baseChange ℂ) (l.baseChange ℂ x) ∈
    H.component i
  have hc := congrArg (fun t => t.baseChange ℂ) hfac
  rw [LinearMap.baseChange_comp] at hc
  change (((LinearMap.ker f.linear).subtype.baseChange ℂ).comp (l.baseChange ℂ)) x ∈
    H.component i
  rw [hc]
  exact g.preserves i ⟨x,hx,rfl⟩

theorem kernelLift_factorization_linear (f : RealHodgeMorphism H H')
    (g : RealHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    f.kernelInclusion.linear.comp (f.kernelLift g hzero).linear = g.linear := rfl

theorem kernelLift_factorization (f : RealHodgeMorphism H H')
    (g : RealHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    comp f.kernelInclusion (f.kernelLift g hzero) = g :=
  linear_ext (f.kernelLift_factorization_linear g hzero)

theorem kernelLift_unique_linear (f : RealHodgeMorphism H H')
    (g : RealHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0)
    (lift : RealHodgeMorphism A f.kernel)
    (hfac : f.kernelInclusion.linear.comp lift.linear = g.linear) :
    lift.linear = (f.kernelLift g hzero).linear := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (lift.linear x : V) = g.linear x
  exact congrArg (fun t : U →ₗ[ℝ] V => t x) hfac

theorem kernelLift_unique (f : RealHodgeMorphism H H')
    (g : RealHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0)
    (lift : RealHodgeMorphism A f.kernel)
    (hfac : comp f.kernelInclusion lift = g) : lift = f.kernelLift g hzero := by
  apply linear_ext
  exact f.kernelLift_unique_linear g hzero lift (congrArg RealHodgeMorphism.linear hfac)

theorem kernel_existsUnique (f : RealHodgeMorphism H H')
    (g : RealHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    ∃! lift : RealHodgeMorphism A f.kernel, comp f.kernelInclusion lift = g := by
  refine ⟨f.kernelLift g hzero, f.kernelLift_factorization g hzero, ?_⟩
  intro lift hfac
  exact f.kernelLift_unique g hzero lift hfac

/-- Descent from the actual real cokernel, with quotient-component preservation. -/
def cokernelDesc (f : RealHodgeMorphism H H') (g : RealHodgeMorphism H' B)
    (hzero : g.linear.comp f.linear = 0) : RealHodgeMorphism f.cokernel B := by
  have hk : LinearMap.range f.linear ≤ LinearMap.ker g.linear := by
    rintro y ⟨x, rfl⟩
    change g.linear (f.linear x) = 0
    exact congrArg (fun t : V →ₗ[ℝ] W => t x) hzero
  let l : (V' ⧸ LinearMap.range f.linear) →ₗ[ℝ] W :=
    (LinearMap.range f.linear).liftQ g.linear hk
  have hfac : l.comp (LinearMap.range f.linear).mkQ = g.linear :=
    Submodule.liftQ_mkQ _ _ _
  refine { linear := l, preserves := ?_ }
  intro i
  rintro y ⟨x, hx, rfl⟩
  change x ∈ (H'.component i).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) at hx
  obtain ⟨z, hz, hzx⟩ := hx
  rw [← hzx]
  have hc := congrArg (fun t => t.baseChange ℂ) hfac
  rw [LinearMap.baseChange_comp] at hc
  change ((l.baseChange ℂ).comp ((LinearMap.range f.linear).mkQ.baseChange ℂ)) z ∈
    B.component i
  rw [hc]
  exact g.preserves i ⟨z,hz,rfl⟩

theorem cokernelDesc_factorization_linear (f : RealHodgeMorphism H H')
    (g : RealHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    (f.cokernelDesc g hzero).linear.comp f.cokernelProjection.linear = g.linear :=
  Submodule.liftQ_mkQ _ _ _

theorem cokernelDesc_factorization (f : RealHodgeMorphism H H')
    (g : RealHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    comp (f.cokernelDesc g hzero) f.cokernelProjection = g :=
  linear_ext (f.cokernelDesc_factorization_linear g hzero)

theorem cokernelDesc_unique_linear (f : RealHodgeMorphism H H')
    (g : RealHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0)
    (desc : RealHodgeMorphism f.cokernel B)
    (hfac : desc.linear.comp f.cokernelProjection.linear = g.linear) :
    desc.linear = (f.cokernelDesc g hzero).linear := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (LinearMap.range f.linear).mkQ_surjective x
  exact (congrArg (fun t : V' →ₗ[ℝ] W => t v) hfac).trans
    (congrArg (fun t : V' →ₗ[ℝ] W => t v)
      (f.cokernelDesc_factorization_linear g hzero)).symm

theorem cokernelDesc_unique (f : RealHodgeMorphism H H')
    (g : RealHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0)
    (desc : RealHodgeMorphism f.cokernel B)
    (hfac : comp desc f.cokernelProjection = g) : desc = f.cokernelDesc g hzero := by
  apply linear_ext
  exact f.cokernelDesc_unique_linear g hzero desc (congrArg RealHodgeMorphism.linear hfac)

theorem cokernel_existsUnique (f : RealHodgeMorphism H H')
    (g : RealHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    ∃! desc : RealHodgeMorphism f.cokernel B, comp desc f.cokernelProjection = g := by
  refine ⟨f.cokernelDesc g hzero, f.cokernelDesc_factorization g hzero, ?_⟩
  intro desc hfac
  exact f.cokernelDesc_unique g hzero desc hfac

end CodexAIGC.MixedHodge.RealHodgeMorphism
