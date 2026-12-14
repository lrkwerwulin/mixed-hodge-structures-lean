import CodexAIGCPureSubquotients

/-! Unbundled kernel and cokernel universal properties for actual rational pure
Hodge morphisms. All filtration preservation uses the actual scalar extension. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PureHodgeMorphism

open Complexification

variable {U V V' W : Type*}
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  {k : ℤ} {A : PureHodgeStructure U k} {H : PureHodgeStructure V k}
  {H' : PureHodgeStructure V' k} {B : PureHodgeStructure W k}

theorem linear_ext {f g : PureHodgeMorphism H H'} (h : f.linear = g.linear) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The lift into the actual rational kernel, with induced-filtration preservation. -/
def kernelLift (f : PureHodgeMorphism H H') (g : PureHodgeMorphism A H)
    (hzero : f.linear.comp g.linear = 0) : PureHodgeMorphism A f.kernel := by
  let l : U →ₗ[ℚ] LinearMap.ker f.linear :=
    g.linear.codRestrict (LinearMap.ker f.linear) (fun x => by
      change f.linear (g.linear x) = 0
      exact congrArg (fun t : U →ₗ[ℚ] V' => t x) hzero)
  have hfac : (LinearMap.ker f.linear).subtype.comp l = g.linear := rfl
  refine { linear := l, preserves := ?_ }
  intro p
  rintro y ⟨x, hx, rfl⟩
  change ((LinearMap.ker f.linear).subtype.baseChange ℂ) (l.baseChange ℂ x) ∈
    H.hodge.step p
  have hc := congrArg (fun t => t.baseChange ℂ) hfac
  rw [LinearMap.baseChange_comp] at hc
  change (((LinearMap.ker f.linear).subtype.baseChange ℂ).comp (l.baseChange ℂ)) x ∈
    H.hodge.step p
  rw [hc]
  exact g.preserves_step p hx

theorem kernelLift_factorization_linear (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    f.kernelInclusion.linear.comp (f.kernelLift g hzero).linear = g.linear := rfl

theorem kernelLift_factorization (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    comp f.kernelInclusion (f.kernelLift g hzero) = g :=
  linear_ext (f.kernelLift_factorization_linear g hzero)

theorem kernelLift_unique_linear (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0)
    (lift : PureHodgeMorphism A f.kernel)
    (hfac : f.kernelInclusion.linear.comp lift.linear = g.linear) :
    lift.linear = (f.kernelLift g hzero).linear := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (lift.linear x : V) = g.linear x
  exact congrArg (fun t : U →ₗ[ℚ] V => t x) hfac

theorem kernelLift_unique (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0)
    (lift : PureHodgeMorphism A f.kernel)
    (hfac : comp f.kernelInclusion lift = g) : lift = f.kernelLift g hzero := by
  apply linear_ext
  exact f.kernelLift_unique_linear g hzero lift (congrArg PureHodgeMorphism.linear hfac)

theorem kernel_existsUnique (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    ∃! lift : PureHodgeMorphism A f.kernel, comp f.kernelInclusion lift = g := by
  refine ⟨f.kernelLift g hzero, f.kernelLift_factorization g hzero, ?_⟩
  intro lift hfac
  exact f.kernelLift_unique g hzero lift hfac

/-- Descent from the actual rational cokernel, with quotient-filtration preservation. -/
def cokernelDesc (f : PureHodgeMorphism H H') (g : PureHodgeMorphism H' B)
    (hzero : g.linear.comp f.linear = 0) : PureHodgeMorphism f.cokernel B := by
  have hk : LinearMap.range f.linear ≤ LinearMap.ker g.linear := by
    rintro y ⟨x, rfl⟩
    change g.linear (f.linear x) = 0
    exact congrArg (fun t : V →ₗ[ℚ] W => t x) hzero
  let l : (V' ⧸ LinearMap.range f.linear) →ₗ[ℚ] W :=
    (LinearMap.range f.linear).liftQ g.linear hk
  have hfac : l.comp (LinearMap.range f.linear).mkQ = g.linear :=
    Submodule.liftQ_mkQ _ _ _
  refine { linear := l, preserves := ?_ }
  intro p
  rintro y ⟨x, hx, rfl⟩
  change x ∈ (H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) at hx
  obtain ⟨z, hz, hzx⟩ := hx
  rw [← hzx]
  have hc := congrArg (fun t => t.baseChange ℂ) hfac
  rw [LinearMap.baseChange_comp] at hc
  change ((l.baseChange ℂ).comp ((LinearMap.range f.linear).mkQ.baseChange ℂ)) z ∈
    B.hodge.step p
  rw [hc]
  exact g.preserves_step p hz

theorem cokernelDesc_factorization_linear (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    (f.cokernelDesc g hzero).linear.comp f.cokernelProjection.linear = g.linear :=
  Submodule.liftQ_mkQ _ _ _

theorem cokernelDesc_factorization (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    comp (f.cokernelDesc g hzero) f.cokernelProjection = g :=
  linear_ext (f.cokernelDesc_factorization_linear g hzero)

theorem cokernelDesc_unique_linear (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0)
    (desc : PureHodgeMorphism f.cokernel B)
    (hfac : desc.linear.comp f.cokernelProjection.linear = g.linear) :
    desc.linear = (f.cokernelDesc g hzero).linear := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (LinearMap.range f.linear).mkQ_surjective x
  exact (congrArg (fun t : V' →ₗ[ℚ] W => t v) hfac).trans
    (congrArg (fun t : V' →ₗ[ℚ] W => t v)
      (f.cokernelDesc_factorization_linear g hzero)).symm

theorem cokernelDesc_unique (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0)
    (desc : PureHodgeMorphism f.cokernel B)
    (hfac : comp desc f.cokernelProjection = g) : desc = f.cokernelDesc g hzero := by
  apply linear_ext
  exact f.cokernelDesc_unique_linear g hzero desc (congrArg PureHodgeMorphism.linear hfac)

theorem cokernel_existsUnique (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    ∃! desc : PureHodgeMorphism f.cokernel B, comp desc f.cokernelProjection = g := by
  refine ⟨f.cokernelDesc g hzero, f.cokernelDesc_factorization g hzero, ?_⟩
  intro desc hfac
  exact f.cokernelDesc_unique g hzero desc hfac

end CodexAIGC.MixedHodge.PureHodgeMorphism
