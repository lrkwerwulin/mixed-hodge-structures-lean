import CodexAIGCFieldMixedSubquotients
import CodexAIGCFieldHodgeCategories

/-! Unbundled kernel and cokernel universal properties for actual rational mixed
Hodge morphisms. All filtration preservation uses the actual scalar extension. -/

noncomputable section

namespace CodexAIGC.MixedHodge.FieldMixedHodgeMorphism

open FieldComplexification

variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {U V V' W : Type*}
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {A : FieldMixedHodgeStructure K U} {H : FieldMixedHodgeStructure K V}
  {H' : FieldMixedHodgeStructure K V'} {B : FieldMixedHodgeStructure K W}

theorem linear_ext {f g : FieldMixedHodgeMorphism H H'} (h : f.linear = g.linear) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The lift into the actual rational kernel, with induced-filtration preservation. -/
def kernelLift (f : FieldMixedHodgeMorphism H H') (g : FieldMixedHodgeMorphism A H)
    (hzero : f.linear.comp g.linear = 0) : FieldMixedHodgeMorphism A f.kernel := by
  let l : U →ₗ[K] LinearMap.ker f.linear :=
    g.linear.codRestrict (LinearMap.ker f.linear) (fun x => by
      change f.linear (g.linear x) = 0
      exact congrArg (fun t : U →ₗ[K] V' => t x) hzero)
  have hfac : (LinearMap.ker f.linear).subtype.comp l = g.linear := rfl
  refine { linear := l, weight_preserves := ?_, hodge_preserves := ?_ }
  · intro n
    rintro y ⟨x, hx, rfl⟩
    change g.linear x ∈ H.weight.step n
    exact g.weight_preserves n ⟨x, hx, rfl⟩
  · intro p
    rintro y ⟨x, hx, rfl⟩
    change ((LinearMap.ker f.linear).subtype.baseChange ℂ) (l.baseChange ℂ x) ∈
      H.hodge.step p
    have hc := congrArg (fun t => t.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp] at hc
    change (((LinearMap.ker f.linear).subtype.baseChange ℂ).comp (l.baseChange ℂ)) x ∈
      H.hodge.step p
    rw [hc]
    exact g.hodge_preserves p ⟨x, hx, rfl⟩

theorem kernelLift_factorization_linear (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    f.kernelInclusion.linear.comp (f.kernelLift g hzero).linear = g.linear := rfl

theorem kernelLift_factorization (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    comp f.kernelInclusion (f.kernelLift g hzero) = g :=
  linear_ext (f.kernelLift_factorization_linear g hzero)

theorem kernelLift_unique_linear (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0)
    (lift : FieldMixedHodgeMorphism A f.kernel)
    (hfac : f.kernelInclusion.linear.comp lift.linear = g.linear) :
    lift.linear = (f.kernelLift g hzero).linear := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (lift.linear x : V) = g.linear x
  exact congrArg (fun t : U →ₗ[K] V => t x) hfac

theorem kernelLift_unique (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0)
    (lift : FieldMixedHodgeMorphism A f.kernel)
    (hfac : comp f.kernelInclusion lift = g) : lift = f.kernelLift g hzero := by
  apply linear_ext
  exact f.kernelLift_unique_linear g hzero lift (congrArg FieldMixedHodgeMorphism.linear hfac)

theorem kernel_existsUnique (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    ∃! lift : FieldMixedHodgeMorphism A f.kernel, comp f.kernelInclusion lift = g := by
  refine ⟨f.kernelLift g hzero, f.kernelLift_factorization g hzero, ?_⟩
  intro lift hfac
  exact f.kernelLift_unique g hzero lift hfac

/-- Descent from the actual rational cokernel, with quotient-filtration preservation. -/
def cokernelDesc (f : FieldMixedHodgeMorphism H H') (g : FieldMixedHodgeMorphism H' B)
    (hzero : g.linear.comp f.linear = 0) : FieldMixedHodgeMorphism f.cokernel B := by
  have hk : LinearMap.range f.linear ≤ LinearMap.ker g.linear := by
    rintro y ⟨x, rfl⟩
    change g.linear (f.linear x) = 0
    exact congrArg (fun t : V →ₗ[K] W => t x) hzero
  let l : (V' ⧸ LinearMap.range f.linear) →ₗ[K] W :=
    (LinearMap.range f.linear).liftQ g.linear hk
  have hfac : l.comp (LinearMap.range f.linear).mkQ = g.linear :=
    Submodule.liftQ_mkQ _ _ _
  refine { linear := l, weight_preserves := ?_, hodge_preserves := ?_ }
  · intro n
    rintro y ⟨x, hx, rfl⟩
    change x ∈ (H'.weight.step n).map (LinearMap.range f.linear).mkQ at hx
    obtain ⟨z, hz, hzx⟩ := hx
    rw [← hzx]
    change (l.comp (LinearMap.range f.linear).mkQ) z ∈ B.weight.step n
    rw [hfac]
    exact g.weight_preserves n ⟨z, hz, rfl⟩
  · intro p
    rintro y ⟨x, hx, rfl⟩
    change x ∈ (H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) at hx
    obtain ⟨z, hz, hzx⟩ := hx
    rw [← hzx]
    have hc := congrArg (fun t => t.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp] at hc
    change ((l.baseChange ℂ).comp ((LinearMap.range f.linear).mkQ.baseChange ℂ)) z ∈
      B.hodge.step p
    rw [hc]
    exact g.hodge_preserves p ⟨z, hz, rfl⟩

theorem cokernelDesc_factorization_linear (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    (f.cokernelDesc g hzero).linear.comp f.cokernelProjection.linear = g.linear :=
  Submodule.liftQ_mkQ _ _ _

theorem cokernelDesc_factorization (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    comp (f.cokernelDesc g hzero) f.cokernelProjection = g :=
  linear_ext (f.cokernelDesc_factorization_linear g hzero)

theorem cokernelDesc_unique_linear (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0)
    (desc : FieldMixedHodgeMorphism f.cokernel B)
    (hfac : desc.linear.comp f.cokernelProjection.linear = g.linear) :
    desc.linear = (f.cokernelDesc g hzero).linear := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (LinearMap.range f.linear).mkQ_surjective x
  exact (congrArg (fun t : V' →ₗ[K] W => t v) hfac).trans
    (congrArg (fun t : V' →ₗ[K] W => t v)
      (f.cokernelDesc_factorization_linear g hzero)).symm

theorem cokernelDesc_unique (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0)
    (desc : FieldMixedHodgeMorphism f.cokernel B)
    (hfac : comp desc f.cokernelProjection = g) : desc = f.cokernelDesc g hzero := by
  apply linear_ext
  exact f.cokernelDesc_unique_linear g hzero desc (congrArg FieldMixedHodgeMorphism.linear hfac)

theorem cokernel_existsUnique (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    ∃! desc : FieldMixedHodgeMorphism f.cokernel B, comp desc f.cokernelProjection = g := by
  refine ⟨f.cokernelDesc g hzero, f.cokernelDesc_factorization g hzero, ?_⟩
  intro desc hfac
  exact f.cokernelDesc_unique g hzero desc hfac

end CodexAIGC.MixedHodge.FieldMixedHodgeMorphism
