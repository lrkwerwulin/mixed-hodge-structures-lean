import CodexAIGCRationalizedMixedSubquotients
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
variable {U V V' W : Type*}
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup V'] [Module R V'] [Module.Finite R V']
  [AddCommGroup W] [Module R W] [Module.Finite R W]
  {A : RationalizedCoefficientMixedHodgeStructure R K e U}
  {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {H' : RationalizedCoefficientMixedHodgeStructure R K e V'}
  {B : RationalizedCoefficientMixedHodgeStructure R K e W}
/-- The lift into the actual rational kernel, with induced-filtration preservation. -/
def kernelLift (f : RationalizedCoefficientMixedHodgeMorphism H H') (g : RationalizedCoefficientMixedHodgeMorphism A H)
    (hzero : f.linear.comp g.linear = 0) : RationalizedCoefficientMixedHodgeMorphism A f.kernel := by
  let l : U →ₗ[R] LinearMap.ker f.linear :=
    g.linear.codRestrict (LinearMap.ker f.linear) (fun x => by
      change f.linear (g.linear x) = 0
      exact congrArg (fun t : U →ₗ[R] V' => t x) hzero)
  have hfac : (LinearMap.ker f.linear).subtype.comp l = g.linear := rfl
  refine { linear := l, weight_preserves := ?_, hodge_preserves := ?_ }
  · intro n
    rintro y ⟨x,hx,rfl⟩
    have hi : f.kernelInclusion.linear.baseChange K (l.baseChange K x)∈H.weight.step n := by
      have hc := congrArg (fun t => t.baseChange K) hfac
      rw [LinearMap.baseChange_comp] at hc
      change (((LinearMap.ker f.linear).subtype.baseChange K).comp (l.baseChange K)) x∈H.weight.step n
      rw [hc]
      exact g.weight_preserves n ⟨x,hx,rfl⟩
    have hj : Function.Injective (f.kernelInclusion.fieldMorphism.linear) :=
      Coefficient.baseChange_injective (K:=K) _ Subtype.val_injective
    obtain ⟨z,hz,he⟩ := f.kernelInclusion.fieldMorphism.lift_weight_step n
      ⟨l.baseChange K x,rfl⟩ hi
    exact hj he ▸ hz
  · intro p
    rintro y ⟨x,hx,rfl⟩
    have hi : (f.kernelInclusion.linear.baseChange K).baseChange ℂ
        ((l.baseChange K).baseChange ℂ x)∈H.fieldHodge.hodge.step p := by
      have hc := congrArg (fun t => (t.baseChange K).baseChange ℂ) hfac
      simp only [LinearMap.baseChange_comp] at hc
      change ((((LinearMap.ker f.linear).subtype.baseChange K).baseChange ℂ).comp
        ((l.baseChange K).baseChange ℂ)) x∈H.fieldHodge.hodge.step p
      rw [hc]
      exact g.hodge_preserves p ⟨x,hx,rfl⟩
    have hj : Function.Injective (f.kernelInclusion.fieldMorphism.linear.baseChange ℂ) :=
      Module.Flat.lTensor_preserves_injective_linearMap _
        (Coefficient.baseChange_injective (K:=K) _ Subtype.val_injective)
    obtain ⟨z,hz,he⟩ := f.kernelInclusion.fieldMorphism.lift_hodge_step p
      ⟨(l.baseChange K).baseChange ℂ x,rfl⟩ hi
    exact hj he ▸ hz
omit [IsScalarTower R K ℂ] in
theorem kernelLift_factorization_linear (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    f.kernelInclusion.linear.comp (f.kernelLift g hzero).linear = g.linear := rfl

omit [IsScalarTower R K ℂ] in
theorem kernelLift_factorization (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    comp f.kernelInclusion (f.kernelLift g hzero) = g :=
  linear_ext (f.kernelLift_factorization_linear g hzero)

omit [IsScalarTower R K ℂ] in
theorem kernelLift_unique_linear (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0)
    (lift : RationalizedCoefficientMixedHodgeMorphism A f.kernel)
    (hfac : f.kernelInclusion.linear.comp lift.linear = g.linear) :
    lift.linear = (f.kernelLift g hzero).linear := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (lift.linear x : V) = g.linear x
  exact congrArg (fun t : U →ₗ[R] V => t x) hfac

omit [IsScalarTower R K ℂ] in
theorem kernelLift_unique (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0)
    (lift : RationalizedCoefficientMixedHodgeMorphism A f.kernel)
    (hfac : comp f.kernelInclusion lift = g) : lift = f.kernelLift g hzero := by
  apply linear_ext
  exact f.kernelLift_unique_linear g hzero lift (congrArg RationalizedCoefficientMixedHodgeMorphism.linear hfac)

omit [IsScalarTower R K ℂ] in
theorem kernel_existsUnique (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism A H) (hzero : f.linear.comp g.linear = 0) :
    ∃! lift : RationalizedCoefficientMixedHodgeMorphism A f.kernel, comp f.kernelInclusion lift = g := by
  refine ⟨f.kernelLift g hzero, f.kernelLift_factorization g hzero, ?_⟩
  intro lift hfac
  exact f.kernelLift_unique g hzero lift hfac

/-- Descent from the actual rational cokernel, with quotient-filtration preservation. -/
def cokernelDesc (f : RationalizedCoefficientMixedHodgeMorphism H H') (g : RationalizedCoefficientMixedHodgeMorphism H' B)
    (hzero : g.linear.comp f.linear = 0) : RationalizedCoefficientMixedHodgeMorphism f.cokernel B := by
  have hk : LinearMap.range f.linear ≤ LinearMap.ker g.linear := by
    rintro y ⟨x, rfl⟩
    change g.linear (f.linear x) = 0
    exact congrArg (fun t : V →ₗ[R] W => t x) hzero
  let l : (V' ⧸ LinearMap.range f.linear) →ₗ[R] W :=
    (LinearMap.range f.linear).liftQ g.linear hk
  have hfac : l.comp (LinearMap.range f.linear).mkQ = g.linear :=
    Submodule.liftQ_mkQ _ _ _
  refine { linear := l, weight_preserves := ?_, hodge_preserves := ?_ }
  · intro n
    rintro y ⟨x,hx,rfl⟩
    have hs : Function.Surjective f.cokernelProjection.fieldMorphism.linear :=
      LinearMap.baseChange_surjective K (LinearMap.range f.linear).mkQ_surjective
    obtain ⟨z,hz,hzx⟩ := f.cokernelProjection.fieldMorphism.lift_weight_step n (hs x) hx
    rw [← hzx]
    have hc := congrArg (fun t => t.baseChange K) hfac
    rw [LinearMap.baseChange_comp] at hc
    change ((l.baseChange K).comp ((LinearMap.range f.linear).mkQ.baseChange K)) z∈B.weight.step n
    rw [hc]
    exact g.weight_preserves n ⟨z,hz,rfl⟩
  · intro p
    rintro y ⟨x,hx,rfl⟩
    have hs : Function.Surjective (f.cokernelProjection.fieldMorphism.linear.baseChange ℂ) :=
      LinearMap.baseChange_surjective ℂ
        (LinearMap.baseChange_surjective K (LinearMap.range f.linear).mkQ_surjective)
    obtain ⟨z,hz,hzx⟩ := f.cokernelProjection.fieldMorphism.lift_hodge_step p (hs x) hx
    rw [← hzx]
    have hc := congrArg (fun t => (t.baseChange K).baseChange ℂ) hfac
    simp only [LinearMap.baseChange_comp] at hc
    change (((l.baseChange K).baseChange ℂ).comp
      (((LinearMap.range f.linear).mkQ.baseChange K).baseChange ℂ)) z∈B.fieldHodge.hodge.step p
    rw [hc]
    exact g.hodge_preserves p ⟨z,hz,rfl⟩
omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem cokernelDesc_factorization_linear (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    (f.cokernelDesc g hzero).linear.comp f.cokernelProjection.linear = g.linear :=
  Submodule.liftQ_mkQ _ _ _

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem cokernelDesc_factorization (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    comp (f.cokernelDesc g hzero) f.cokernelProjection = g :=
  linear_ext (f.cokernelDesc_factorization_linear g hzero)

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem cokernelDesc_unique_linear (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0)
    (desc : RationalizedCoefficientMixedHodgeMorphism f.cokernel B)
    (hfac : desc.linear.comp f.cokernelProjection.linear = g.linear) :
    desc.linear = (f.cokernelDesc g hzero).linear := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (LinearMap.range f.linear).mkQ_surjective x
  exact (congrArg (fun t : V' →ₗ[R] W => t v) hfac).trans
    (congrArg (fun t : V' →ₗ[R] W => t v)
      (f.cokernelDesc_factorization_linear g hzero)).symm

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem cokernelDesc_unique (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0)
    (desc : RationalizedCoefficientMixedHodgeMorphism f.cokernel B)
    (hfac : comp desc f.cokernelProjection = g) : desc = f.cokernelDesc g hzero := by
  apply linear_ext
  exact f.cokernelDesc_unique_linear g hzero desc (congrArg RationalizedCoefficientMixedHodgeMorphism.linear hfac)

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem cokernel_existsUnique (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism H' B) (hzero : g.linear.comp f.linear = 0) :
    ∃! desc : RationalizedCoefficientMixedHodgeMorphism f.cokernel B, comp desc f.cokernelProjection = g := by
  refine ⟨f.cokernelDesc g hzero, f.cokernelDesc_factorization g hzero, ?_⟩
  intro desc hfac
  exact f.cokernelDesc_unique g hzero desc hfac

end CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism
