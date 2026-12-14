import CodexAIGCLogDifferentialScalarAction
import CodexAIGCQuotientScalarTransfer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace
open scoped TensorProduct
namespace CodexAIGC.LogDifferentialModuleConstruction
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)

def coefficientMap (f : HolomorphicFunction X V) : HolomorphicForm X V 1 →ₗ[ℂ] HolomorphicForm X V 1 where
  toFun := coefficientFormMultiply X V 1 f
  map_add' := LogDifferentialScalarAction.coefficient_add X V 1 f
  map_smul' := LogDifferentialScalarAction.coefficient_smul X V 1 f

def ambientMap (f : HolomorphicFunction X V) : LogDifferentialAmbient D V →ₗ[ℂ] LogDifferentialAmbient D V :=
  (coefficientMap V f).prodMap (LogDifferentialScalarAction.tensorMap D V f)

@[implicit_reducible] def ambientModule : Module (HolomorphicFunction X V) (LogDifferentialAmbient D V) := by
  letI := holomorphicFormModuleFunctions X V 1
  letI : SMul (HolomorphicFunction X V) (HolomorphicForm X V 1) := ⟨coefficientFormMultiply X V 1⟩
  exact inferInstanceAs (Module (HolomorphicFunction X V)
    (HolomorphicForm X V 1 × (HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V)))

theorem coefficient_mul (f a : HolomorphicFunction X V) (w : HolomorphicForm X V 1) :
    coefficientFormMultiply X V 1 f (coefficientFormMultiply X V 1 a w) =
      coefficientFormMultiply X V 1 (f*a) w := by
  letI := holomorphicFormModuleFunctions X V 1
  letI : SMul (HolomorphicFunction X V) (HolomorphicForm X V 1) := ⟨coefficientFormMultiply X V 1⟩
  exact (mul_smul f a w).symm

theorem tensorMap_smul (f : HolomorphicFunction X V)
    (t : HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V) :
    LogDifferentialScalarAction.tensorMap D V f t = f • t := by
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (smul_zero f).symm
  | tmul a g => exact (TensorProduct.smul_tmul' f a g).symm
  | add a b ha hb =>
    exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (smul_add f a b).symm)

theorem ambientMap_smul (f : HolomorphicFunction X V) (w : LogDifferentialAmbient D V) :
    letI := ambientModule D V
    letI : SMul (HolomorphicFunction X V) (LogDifferentialAmbient D V) := (ambientModule D V).toSMul
    ambientMap D V f w = f • w := by
  letI := ambientModule D V
  letI : SMul (HolomorphicFunction X V) (LogDifferentialAmbient D V) := (ambientModule D V).toSMul
  exact Prod.ext rfl (tensorMap_smul D V f w.2)

theorem ambientMap_relation (f a : HolomorphicFunction X V) (m : divisorialSubmonoid D V) :
    ambientMap D V f
      (coefficientFormMultiply X V 1 a (holomorphicFunctionDerivative X V m.val),
        -((a*m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m))) =
    (coefficientFormMultiply X V 1 (f*a) (holomorphicFunctionDerivative X V m.val),
      -(((f*a)*m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m))) := by
  apply Prod.ext
  · exact coefficient_mul V f a (holomorphicFunctionDerivative X V m.val)
  · change LogDifferentialScalarAction.tensorMap D V f
      (-((a*m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m))) = _
    rw [map_neg]
    change -((f*(a*m.val)) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m)) =
      -(((f*a)*m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m))
    exact congrArg (fun b : HolomorphicFunction X V =>
      -(b ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m))) (mul_assoc f a m.val).symm

theorem relations_stable (f : HolomorphicFunction X V) :
    logDifferentialRelations D V ≤ (logDifferentialRelations D V).comap (ambientMap D V f) := by
  unfold logDifferentialRelations
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,m⟩,rfl⟩
  change ambientMap D V f _ ∈ logDifferentialRelations D V
  exact (ambientMap_relation D V f a m).symm ▸ Submodule.subset_span ⟨(f*a,m),rfl⟩

def quotientMap (f : HolomorphicFunction X V) : LogDifferentialRaw D V →ₗ[ℂ] LogDifferentialRaw D V :=
  (logDifferentialRelations D V).mapQ (logDifferentialRelations D V) (ambientMap D V f)
    (relations_stable D V f)

theorem quotientMap_class (f : HolomorphicFunction X V) (w : LogDifferentialAmbient D V) :
    letI := ambientModule D V
    letI : SMul (HolomorphicFunction X V) (LogDifferentialAmbient D V) := (ambientModule D V).toSMul
    quotientMap D V f (logDifferentialClass D V w) = logDifferentialClass D V (f • w) :=
  ((logDifferentialRelations D V).mapQ_apply (logDifferentialRelations D V) (ambientMap D V f)
    (h := relations_stable D V f) w).trans (congrArg (logDifferentialClass D V) (ambientMap_smul D V f w))

@[implicit_reducible] def module :
    letI := ambientModule D V
    letI : SMul (HolomorphicFunction X V) (LogDifferentialAmbient D V) := (ambientModule D V).toSMul
    letI : SMul (HolomorphicFunction X V) (LogDifferentialRaw D V) := ⟨fun f w => quotientMap D V f w⟩
    Module (HolomorphicFunction X V) (LogDifferentialRaw D V) :=
  letI := ambientModule D V
  letI : SMul (HolomorphicFunction X V) (LogDifferentialAmbient D V) := (ambientModule D V).toSMul
  QuotientScalarTransfer.module (K := ℂ) (R := HolomorphicFunction X V)
    (M := LogDifferentialAmbient D V) (logDifferentialRelations D V)
    (fun f w => quotientMap D V f w) (quotientMap_class D V)

theorem kernel_quotient (f : HolomorphicFunction X V)
    (u : LogDifferentialAmbient D V →ₗ[ℂ] LogDifferentialAmbient D V)
    (hu : ∀ w, u w = ambientMap D V f w) :
    logDifferentialRelations D V ≤ LinearMap.ker ((logDifferentialClass D V).comp u) := by
  intro w hw
  change (logDifferentialClass D V) (u w) = 0
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact (hu w).symm ▸ (relations_stable D V f hw)

@[implicit_reducible] def moduleOfClass
    (s : HolomorphicFunction X V → LogDifferentialRaw D V → LogDifferentialRaw D V)
    (hs : ∀ f w, s f (logDifferentialClass D V w) = logDifferentialClass D V (ambientMap D V f w)) :
    letI : SMul (HolomorphicFunction X V) (LogDifferentialRaw D V) := ⟨s⟩
    Module (HolomorphicFunction X V) (LogDifferentialRaw D V) := by
  letI := ambientModule D V
  letI : SMul (HolomorphicFunction X V) (LogDifferentialAmbient D V) := (ambientModule D V).toSMul
  exact QuotientScalarTransfer.module (K := ℂ) (R := HolomorphicFunction X V)
    (M := LogDifferentialAmbient D V) (logDifferentialRelations D V) s
    (fun f w => (hs f w).trans (congrArg (logDifferentialClass D V) (ambientMap_smul D V f w)))

theorem ambientTower :
    letI := ambientModule D V
    letI : SMul (HolomorphicFunction X V) (LogDifferentialAmbient D V) := (ambientModule D V).toSMul
    IsScalarTower ℂ (HolomorphicFunction X V) (LogDifferentialAmbient D V) := by
  letI := holomorphicFormModuleFunctions X V 1
  letI : SMul (HolomorphicFunction X V) (HolomorphicForm X V 1) := ⟨coefficientFormMultiply X V 1⟩
  letI : IsScalarTower ℂ (HolomorphicFunction X V) (HolomorphicForm X V 1) :=
    HolomorphicScalarTower.scalarTower X V 1
  letI := ambientModule D V
  letI : SMul (HolomorphicFunction X V) (LogDifferentialAmbient D V) := (ambientModule D V).toSMul
  exact inferInstanceAs (IsScalarTower ℂ (HolomorphicFunction X V)
    (HolomorphicForm X V 1 × (HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V)))

theorem scalarTowerOfClass
    (s : HolomorphicFunction X V → LogDifferentialRaw D V → LogDifferentialRaw D V)
    (hs : ∀ f w, s f (logDifferentialClass D V w) = logDifferentialClass D V (ambientMap D V f w)) :
    letI : SMul (HolomorphicFunction X V) (LogDifferentialRaw D V) := ⟨s⟩
    IsScalarTower ℂ (HolomorphicFunction X V) (LogDifferentialRaw D V) := by
  letI := ambientModule D V
  letI : SMul (HolomorphicFunction X V) (LogDifferentialAmbient D V) := (ambientModule D V).toSMul
  letI : IsScalarTower ℂ (HolomorphicFunction X V) (LogDifferentialAmbient D V) := ambientTower D V
  exact QuotientScalarTransfer.scalarTower (K := ℂ) (R := HolomorphicFunction X V)
    (M := LogDifferentialAmbient D V) (logDifferentialRelations D V) s
    (fun f w => (hs f w).trans (congrArg (logDifferentialClass D V) (ambientMap_smul D V f w)))

end CodexAIGC.LogDifferentialModuleConstruction
