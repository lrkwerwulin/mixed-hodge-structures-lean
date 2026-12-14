import CodexAIGCMeromorphicFractions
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
      (MeromorphicGerm D x.val) := by
  let F := holomorphicRingPresheaf X
  let G := meromorphicRingPresheaf D
  let f := regularToMeromorphicGerm D x.val
  letI : Algebra (HolomorphicGerm X x.val) (MeromorphicGerm D x.val) := f.toAlgebra
  let t₀ : HolomorphicGerm X x.val := F.germ V x.val x.property t
  change IsLocalization.Away t₀ (MeromorphicGerm D x.val)
  have natural (W : Opens X.space) (hx : x.val ∈ W) (a : HolomorphicFunction X W) :
      f (F.germ W x.val hx a) = G.germ W x.val hx (regularToMeromorphic D W a) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply W x.val hx (regularToMeromorphicPresheaf D) a
  obtain ⟨A,hAV,hxA,c,hAc,u,hu⟩ := ht x
  let tA := functionRestrict X hAV t
  have huA (y : A) : tA.val y = u.val.val y * localEquation c (c.chart.val y.val) := hu y
  obtain ⟨q,hq⟩ := CodexAIGC.MeromorphicFractions.exists_inverse D c hAc tA u huA
  have hmul : regularToMeromorphic D A tA * q = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change tA.val ⟨y.val,y.property.1⟩ * q.val.val y = 1
    rw [hq]
    apply mul_inv_cancel₀
    rw [huA]
    apply mul_ne_zero
    · intro h
      have h₁ := congrArg (fun a : HolomorphicFunction X A => a.val ⟨y.val,y.property.1⟩) u.val_inv
      change u.val.val ⟨y.val,y.property.1⟩ * u.inv.val ⟨y.val,y.property.1⟩ = 1 at h₁
      rw [h,zero_mul] at h₁
      exact zero_ne_one h₁
    · exact CodexAIGC.MeromorphicFractions.equation_ne_zero D c (hAc y.property.1) y.property.2
  have ht₀ : F.germ A x.val hxA tA = t₀ :=
    F.germ_res_apply (homOfLE hAV) x.val hxA t
  have hunit : IsUnit (f t₀) := by
    rw [← ht₀, natural]
    let v : (MeromorphicFunction D A)ˣ :=
      ⟨regularToMeromorphic D A tA, q, hmul, by rw [mul_comm]; exact hmul⟩
    exact v.isUnit.map (G.germ A x.val hxA).hom
  apply (isLocalization_iff (Submonoid.powers t₀) (MeromorphicGerm D x.val)).mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s,hs⟩
    obtain ⟨n,rfl⟩ := hs
    change IsUnit (f (t₀ ^ n))
    rw [map_pow]
    exact hunit.pow n
  · intro z
    obtain ⟨U,hxU,b,rfl⟩ := G.exists_germ_eq z
    obtain ⟨W,hWV,hWU,hxW,n,g,hg⟩ :=
      CodexAIGC.MeromorphicFractions.clear_denominator D hxA hxU hAV c hAc t u hu b
    let a := functionRestrict X hWV t
    let b' := meromorphicRestrict D hWU b
    have heq : b' * (regularToMeromorphic D W a)^n = regularToMeromorphic D W g := by
      apply Subtype.ext
      apply Subtype.ext
      funext y
      change b.val.val ⟨y.val,hWU y.property.1,y.property.2⟩ *
        (t.val ⟨y.val,hWV y.property.1⟩)^n = g.val ⟨y.val,y.property.1⟩
      exact (hg ⟨y.val,y.property.1⟩ y.property.2).symm
    have h₁ : F.germ W x.val hxW a = t₀ :=
      F.germ_res_apply (homOfLE hWV) x.val hxW t
    have h₂ : G.germ W x.val hxW b' = G.germ U x.val hxU b :=
      G.germ_res_apply (homOfLE hWU) x.val hxW b
    refine ⟨⟨F.germ W x.val hxW g, ⟨t₀^n,⟨n,rfl⟩⟩⟩, ?_⟩
    change (G.germ U x.val hxU b) * f (t₀^n) = f (F.germ W x.val hxW g)
    rw [map_pow, ← h₁, ← h₂, natural, natural]
    let j := (G.germ W x.val hxW).hom
    change j b' * (j (regularToMeromorphic D W a))^n = j (regularToMeromorphic D W g)
    rw [← map_pow, ← map_mul, heq]
  · intro a b hab
    have hinj : Function.Injective f := TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
      (f := regularToMeromorphicPresheaf D) (fun W _ _ h =>
        CodexAIGC.MeromorphicFractions.restrict_injective D W
          (congrArg (fun y : MeromorphicFunction D W => y.val) h)) x.val
    have hab' : a = b := hinj hab
    exact ⟨1, by rw [hab']⟩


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
      logCoefficientMultiply D V 1 f (logDifferentialComparison D V w) := by
  let U : Opens X.space := V ⊓ D.openComplement
  let h : U ≤ V := inf_le_left
  let C := logDifferentialComparison D V
  let Q := logDifferentialClass D V
  let multiply (a : HolomorphicFunction X V) :
      LogarithmicForm D V 1 →ₗ[ℂ] LogarithmicForm D V 1 :=
    { toFun := logCoefficientMultiply D V 1 a
      map_add' := fun x y => Subtype.ext
        (CodexAIGC.LogDifferentialScalarAction.coefficient_add X U 1
          (functionRestrict X h a) x.val y.val)
      map_smul' := fun z x => Subtype.ext
        (CodexAIGC.LogDifferentialScalarAction.coefficient_smul X U 1
          (functionRestrict X h a) z x.val) }
  let L : LogDifferentialAmbient D V →ₗ[ℂ] LogarithmicForm D V 1 :=
    C.comp (Q.comp (logDifferentialAmbientMultiply D V f))
  let R : LogDifferentialAmbient D V →ₗ[ℂ] LogarithmicForm D V 1 :=
    (multiply f).comp (C.comp Q)
  have compare (b : HolomorphicForm X V 1) (a : HolomorphicFunction X V)
      (g : DivisorialGroupRaw D V) :
      C (Q (b, a ⊗ₜ[ℤ] g)) =
        ordinaryToLogSections D V 1 b + multiply a (dlogGroupRaw D V g) :=
    (Classical.choose_spec (exists_logDifferentialComparison D V)).1 b a g
  have ordinary (b : HolomorphicForm X V 1) :
      ordinaryToLogSections D V 1 (coefficientFormMultiply X V 1 f b) =
        multiply f (ordinaryToLogSections D V 1 b) := by
    apply Subtype.ext
    exact CodexAIGC.HolomorphicRestrictionIdentities.coefficient_restrict X h 1 f b
  have product (a : HolomorphicFunction X V) (b : LogarithmicForm D V 1) :
      multiply (f * a) b = multiply f (multiply a b) := by
    apply Subtype.ext
    change coefficientFormMultiply X U 1 (functionRestrict X h (f * a)) b.val =
      coefficientFormMultiply X U 1 (functionRestrict X h f)
        (coefficientFormMultiply X U 1 (functionRestrict X h a) b.val)
    rw [map_mul]
    exact (holomorphicFormModuleFunctions X U 1).mul_smul
      (functionRestrict X h f) (functionRestrict X h a) b.val
  have pure (b : HolomorphicForm X V 1) (a : HolomorphicFunction X V)
      (g : DivisorialGroupRaw D V) : L (b, a ⊗ₜ[ℤ] g) = R (b, a ⊗ₜ[ℤ] g) := by
    change C (Q (coefficientFormMultiply X V 1 f b, (f * a) ⊗ₜ[ℤ] g)) =
      multiply f (C (Q (b, a ⊗ₜ[ℤ] g)))
    rw [compare, compare, map_add, ordinary, product]
  obtain ⟨⟨b,t⟩,rfl⟩ := (logDifferentialRelations D V).mkQ_surjective w
  change L (b,t) = R (b,t)
  have hOrdinary : L (b,0) = R (b,0) := by
    simpa only [TensorProduct.zero_tmul] using pure b 0 0
  have hTensor (t : HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V) :
      L (0,t) = R (0,t) := by
    induction t using TensorProduct.induction_on with
    | zero =>
      change L 0 = R 0
      simp only [map_zero]
    | tmul a g => exact pure 0 a g
    | add t₁ t₂ ih₁ ih₂ =>
      have hAdd : ((0,t₁+t₂) : LogDifferentialAmbient D V) = (0,t₁) + (0,t₂) := by
        simp only [Prod.mk_add_mk, zero_add]
      rw [hAdd, map_add, map_add, ih₁, ih₂]
  have hParts : ((b,t) : LogDifferentialAmbient D V) = (b,0) + (0,t) := by
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [hParts, map_add, map_add, hOrdinary, hTensor]

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.logDifferentialComparison_O_linear
