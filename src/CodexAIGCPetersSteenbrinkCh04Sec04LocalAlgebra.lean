import CodexAIGCPetersSteenbrinkCh04Sec04LogDifferentials
import CodexAIGCLogDifferentialScalarAction
import CodexAIGCQuotientScalarTransfer
import CodexAIGCLogDifferentialModuleConstruction
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.RingTheory.Localization.Away.Basic

/-! Unnumbered IV.4 formulas: actual stalk localization, rationalized group
completion, and the genuine O_X-module on logarithmic Kahler differentials. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

def regularToMeromorphic {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    HolomorphicFunction X V →ₐ[ℂ] MeromorphicFunction D V where
  toFun f := ⟨functionRestrict X inf_le_left f, by
    intro x
    let c := Classical.choice (D.adapted x.val)
    let O : Opens X.space := V ⊓ ⟨c.chart.val.source, c.chart.val.open_source⟩
    refine ⟨O, inf_le_left, ⟨x.property, c.contains⟩, c,
      (fun y hy => hy.2), 0, functionRestrict X inf_le_left f, ?_⟩
    intro y hy
    simp only [pow_zero, one_mul]
    rfl⟩
  map_one' := by apply Subtype.ext; exact map_one (functionRestrict X inf_le_left)
  map_mul' := by intros; apply Subtype.ext; exact map_mul (functionRestrict X inf_le_left) _ _
  map_zero' := by apply Subtype.ext; exact map_zero (functionRestrict X inf_le_left)
  map_add' := by intros; apply Subtype.ext; exact map_add (functionRestrict X inf_le_left) _ _
  commutes' := by intro c; apply Subtype.ext; exact (functionRestrict X inf_le_left).commutes c

def regularToMeromorphicPresheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    holomorphicRingPresheaf X ⟶ meromorphicRingPresheaf D where
  app V := CommRingCat.ofHom (regularToMeromorphic D V.unop).toRingHom
  naturality := by intros; ext f x; rfl

def LocalReducedEquation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (t : HolomorphicFunction X V) : Prop :=
  ∀ x : V, ∃ O : Opens X.space, ∃ hO : O ≤ V,
    x.val ∈ O ∧ ∃ c : AdaptedChart D.component x.val,
      (O : Set X.space) ⊆ c.chart.val.source ∧
      ∃ u : (HolomorphicFunction X O)ˣ, ∀ y : O,
        t.val ⟨y.val,hO y.property⟩ =
          u.val.val y * localEquation c (c.chart.val y.val)

abbrev HolomorphicGerm (X : AnalyticManifold) (x : X.space) :=
  (holomorphicRingPresheaf X).stalk x

abbrev MeromorphicGerm {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (x : X.space) :=
  (meromorphicRingPresheaf D).stalk x

def regularToMeromorphicGerm {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (x : X.space) :
    HolomorphicGerm X x →+* MeromorphicGerm D x :=
  ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
    (regularToMeromorphicPresheaf D)).hom

/-- O_X(*D)=O_X[t^-1] is a SHEAFWISE localization. No uniform pole-order
bound on every possibly noncompact open set is incorrectly imposed. -/
theorem meromorphicGerm_localization {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (t : HolomorphicFunction X V) (ht : LocalReducedEquation D V t) (x : V) :
    letI : Algebra (HolomorphicGerm X x.val) (MeromorphicGerm D x.val) :=
      (regularToMeromorphicGerm D x.val).toAlgebra
    IsLocalization.Away
      (((holomorphicRingPresheaf X).germ V x.val x.property).hom t)
      (MeromorphicGerm D x.val) := by sorry

def divisorialRationalGroupSheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : ModuleSheaf ℚ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).obj
    (groupCompletionPresheaf (divisorialMonoidSheaf D) ⋙
      ModuleCat.extendScalars (Int.castRingHom ℚ))

theorem divisorialRationalGroupSheaf_native {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty (divisorialRationalGroupSheaf D ≅
      (extend X.space (Int.castRingHom ℚ)).obj
        (groupCompletionSheaf (divisorialMonoidSheaf D))) := by
  exact ⟨((presheafToSheafCompComposeAndSheafifyIso (Opens.grothendieckTopology X.space)
    (ModuleCat.extendScalars (Int.castRingHom ℚ))).app
      (groupCompletionPresheaf (divisorialMonoidSheaf D))).symm⟩

def multiplyFunctionInteger (X : AnalyticManifold) (V : Opens X.space)
    (f : HolomorphicFunction X V) :
    HolomorphicFunction X V →ₗ[ℤ] HolomorphicFunction X V where
  toFun g := f*g
  map_add' := by intro g h; exact mul_add f g h
  map_smul' := by intro n g; exact mul_smul_comm n f g

def logDifferentialAmbientMultiply {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (f : HolomorphicFunction X V) :
    LogDifferentialAmbient D V →ₗ[ℂ] LogDifferentialAmbient D V where
  toFun w := (coefficientFormMultiply X V 1 f w.1, TensorProduct.map (multiplyFunctionInteger X V f)
    (LinearMap.id : DivisorialGroupRaw D V →ₗ[ℤ] DivisorialGroupRaw D V) w.2)
  map_add' := by
    intro a b
    apply Prod.ext
    · exact CodexAIGC.LogDifferentialScalarAction.coefficient_add X V 1 f a.1 b.1
    · exact (TensorProduct.map (multiplyFunctionInteger X V f)
        (LinearMap.id : DivisorialGroupRaw D V →ₗ[ℤ] DivisorialGroupRaw D V)).map_add a.2 b.2
  map_smul' := by
    intro r w
    apply Prod.ext
    · exact CodexAIGC.LogDifferentialScalarAction.coefficient_smul X V 1 f r w.1
    · exact CodexAIGC.LogDifferentialScalarAction.tensor_smul D V f r w.2

def logDifferentialMultiply {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (f : HolomorphicFunction X V) :
    LogDifferentialRaw D V →ₗ[ℂ] LogDifferentialRaw D V :=
  (logDifferentialRelations D V).liftQ
    ((logDifferentialClass D V).comp (logDifferentialAmbientMultiply D V f)) (by
      exact CodexAIGC.LogDifferentialModuleConstruction.kernel_quotient D V f
        (logDifferentialAmbientMultiply D V f) (fun w =>
          Prod.ext rfl (LinearMap.congr_fun
            (CodexAIGC.LogDifferentialScalarAction.tensorMap_eq D V f) w.2).symm))

instance logDifferentialFunctionsModule {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    Module (HolomorphicFunction X V) (LogDifferentialRaw D V) :=
  CodexAIGC.LogDifferentialModuleConstruction.moduleOfClass D V
    (fun f w => logDifferentialMultiply D V f w) (fun f w => by
      change logDifferentialClass D V (logDifferentialAmbientMultiply D V f w) =
        logDifferentialClass D V (CodexAIGC.LogDifferentialModuleConstruction.ambientMap D V f w)
      exact congrArg (logDifferentialClass D V) (Prod.ext rfl (LinearMap.congr_fun
        (CodexAIGC.LogDifferentialScalarAction.tensorMap_eq D V f) w.2).symm))

instance logDifferentialComplexFunctionsTower {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    IsScalarTower ℂ (HolomorphicFunction X V) (LogDifferentialRaw D V) :=
  CodexAIGC.LogDifferentialModuleConstruction.scalarTowerOfClass D V
    (fun f w => logDifferentialMultiply D V f w) (fun f w => by
      change logDifferentialClass D V (logDifferentialAmbientMultiply D V f w) =
        logDifferentialClass D V (CodexAIGC.LogDifferentialModuleConstruction.ambientMap D V f w)
      exact congrArg (logDifferentialClass D V) (Prod.ext rfl (LinearMap.congr_fun
        (CodexAIGC.LogDifferentialScalarAction.tensorMap_eq D V f) w.2).symm))

theorem logDifferentialComparison_O_linear {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (f : HolomorphicFunction X V) (w : LogDifferentialRaw D V) :
    logDifferentialComparison D V (f • w) =
      logCoefficientMultiply D V 1 f (logDifferentialComparison D V w) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
