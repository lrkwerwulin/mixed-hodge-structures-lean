import CodexAIGCPetersSteenbrinkCh04Sec04DivisorialLog
import CodexAIGCHolomorphicRestrictionIdentities
import CodexAIGCQuotientTensorExt

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.DivisorialRestriction
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  {V W : Opens X.space} (h : W ≤ V)

def monoidMap : divisorialSubmonoid D V →* divisorialSubmonoid D W :=
  ((divisorialMonoidSheaf D).obj.map (homOfLE h).op).hom

theorem monoidMap_val (m : divisorialSubmonoid D V) :
    (monoidMap D h m).val = functionRestrict X h m.val := rfl

def groupMap : DivisorialGroupRaw D V →ₗ[ℤ] DivisorialGroupRaw D W :=
  ((groupCompletionPresheaf (divisorialMonoidSheaf D)).map (homOfLE h).op).hom

theorem groupMap_of (m : divisorialSubmonoid D V) :
    groupMap D h (Additive.ofMul (Algebra.GrothendieckGroup.of m)) =
      Additive.ofMul (Algebra.GrothendieckGroup.of (monoidMap D h m)) := by
  let u : divisorialSubmonoid D V →* Algebra.GrothendieckGroup (divisorialSubmonoid D W) :=
    (Algebra.GrothendieckGroup.of : divisorialSubmonoid D W →*
      Algebra.GrothendieckGroup (divisorialSubmonoid D W)).comp (monoidMap D h)
  have he := (Algebra.GrothendieckGroup.lift (M := divisorialSubmonoid D V)
    (G := Algebra.GrothendieckGroup (divisorialSubmonoid D W))).symm_apply_apply u
  change (Algebra.GrothendieckGroup.lift u).comp Algebra.GrothendieckGroup.of = u at he
  have hv := congrArg (fun q : divisorialSubmonoid D V →*
    Algebra.GrothendieckGroup (divisorialSubmonoid D W) => q m) he
  exact congrArg Additive.ofMul hv

def tensorMap : (HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V) →ₗ[ℂ]
    (HolomorphicFunction X W ⊗[ℤ] DivisorialGroupRaw D W) :=
  TensorProduct.AlgebraTensorModule.map (functionRestrict X h).toLinearMap (groupMap D h)

theorem tensorMap_tmul (f : HolomorphicFunction X V) (g : DivisorialGroupRaw D V) :
    tensorMap D h (f ⊗ₜ[ℤ] g) = functionRestrict X h f ⊗ₜ[ℤ] groupMap D h g :=
  TensorProduct.AlgebraTensorModule.map_tmul _ _ f g

def ambientMap :
    (HolomorphicForm X V 1 × (HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V)) →ₗ[ℂ]
    (HolomorphicForm X W 1 × (HolomorphicFunction X W ⊗[ℤ] DivisorialGroupRaw D W)) :=
  (formRestrict X h 1).prodMap (tensorMap D h)

theorem ambientMap_apply (w : HolomorphicForm X V 1) (f : HolomorphicFunction X V)
    (g : DivisorialGroupRaw D V) :
    ambientMap D h (w,f ⊗ₜ[ℤ] g) =
      (formRestrict X h 1 w,functionRestrict X h f ⊗ₜ[ℤ] groupMap D h g) :=
  Prod.ext rfl (tensorMap_tmul D h f g)

theorem ambientMap_relation (f : HolomorphicFunction X V) (m : divisorialSubmonoid D V) :
    ambientMap D h (coefficientFormMultiply X V 1 f (holomorphicFunctionDerivative X V m.val),
      -((f*m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m))) =
    (coefficientFormMultiply X W 1 (functionRestrict X h f)
        (holomorphicFunctionDerivative X W (monoidMap D h m).val),
      -((functionRestrict X h f * (monoidMap D h m).val) ⊗ₜ[ℤ]
        Additive.ofMul (Algebra.GrothendieckGroup.of (monoidMap D h m)))) := by
  have ha : formRestrict X h 1 (coefficientFormMultiply X V 1 f (holomorphicFunctionDerivative X V m.val)) =
      coefficientFormMultiply X W 1 (functionRestrict X h f)
        (holomorphicFunctionDerivative X W (monoidMap D h m).val) :=
    (HolomorphicRestrictionIdentities.coefficient_restrict X h 1 f
      (holomorphicFunctionDerivative X V m.val)).trans
        (congrArg (coefficientFormMultiply X W 1 (functionRestrict X h f))
          (HolomorphicRestrictionIdentities.derivative_restrict X h m.val))
  have hb0 : tensorMap D h ((f*m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m)) =
      (functionRestrict X h f * (monoidMap D h m).val) ⊗ₜ[ℤ]
        Additive.ofMul (Algebra.GrothendieckGroup.of (monoidMap D h m)) :=
    (tensorMap_tmul D h (f*m.val) _).trans (congrArg₂
      (fun (a : HolomorphicFunction X W) (b : DivisorialGroupRaw D W) => a ⊗ₜ[ℤ] b)
        (map_mul (functionRestrict X h) f m.val) (groupMap_of D h m))
  have hb := (map_neg (tensorMap D h) _).trans (congrArg Neg.neg hb0)
  exact Prod.ext ha hb




abbrev Ambient (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :=
  HolomorphicForm X V 1 × (HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V)

instance ambientAddCommGroup (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    AddCommGroup (Ambient D V) := Module.addCommMonoidToAddCommGroup ℂ

def relations (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    Submodule ℂ (Ambient D V) :=
  Submodule.span ℂ (Set.range (fun z : HolomorphicFunction X V × divisorialSubmonoid D V =>
    (coefficientFormMultiply X V 1 z.1 (holomorphicFunctionDerivative X V z.2.val),
      -((z.1*z.2.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of z.2)))))

theorem relations_stable : relations D V ≤ (relations D W).comap (ambientMap D h) := by
  unfold relations
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨f,m⟩,rfl⟩
  change ambientMap D h
    (coefficientFormMultiply X V 1 f (holomorphicFunctionDerivative X V m.val),
      -((f*m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m))) ∈
      Submodule.span ℂ (Set.range (fun z : HolomorphicFunction X W × divisorialSubmonoid D W =>
        (coefficientFormMultiply X W 1 z.1 (holomorphicFunctionDerivative X W z.2.val),
          -((z.1*z.2.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of z.2)))))
  exact (ambientMap_relation D h f m).symm ▸ (Submodule.subset_span
    ⟨(functionRestrict X h f,monoidMap D h m),rfl⟩)

def quotientMap : Ambient D V ⧸ relations D V →ₗ[ℂ] Ambient D W ⧸ relations D W :=
  (relations D V).mapQ (relations D W) (ambientMap D h) (relations_stable D h)

def normalized (L : Ambient D V ⧸ relations D V →ₗ[ℂ] Ambient D W ⧸ relations D W) : Prop :=
  ∀ (w : HolomorphicForm X V 1) (f : HolomorphicFunction X V) (g : DivisorialGroupRaw D V),
    L ((relations D V).mkQ (w,f ⊗ₜ[ℤ] g)) =
      (relations D W).mkQ (formRestrict X h 1 w,functionRestrict X h f ⊗ₜ[ℤ] groupMap D h g)

theorem quotientMap_apply (w : HolomorphicForm X V 1) (f : HolomorphicFunction X V)
    (g : DivisorialGroupRaw D V) :
    quotientMap D h ((relations D V).mkQ (w,f ⊗ₜ[ℤ] g)) =
      (relations D W).mkQ (formRestrict X h 1 w,functionRestrict X h f ⊗ₜ[ℤ] groupMap D h g) :=
  ((relations D V).mapQ_apply (relations D W) (ambientMap D h)
    (h := relations_stable D h) (w,f ⊗ₜ[ℤ] g)).trans
      (congrArg (relations D W).mkQ (ambientMap_apply D h w f g))

theorem quotientMap_unique (v : Ambient D V ⧸ relations D V →ₗ[ℂ] Ambient D W ⧸ relations D W)
    (hv : normalized D h v) : v = quotientMap D h := by
  apply QuotientTensorExt.ext (K := ℂ) (A := HolomorphicFunction X V)
    (M := HolomorphicForm X V 1) (G := DivisorialGroupRaw D V)
    (N := Ambient D W ⧸ relations D W) (relations D V)
  intro w f g
  exact (hv w f g).trans (quotientMap_apply D h w f g).symm

theorem exists_quotientMap :
    ∃! L : Ambient D V ⧸ relations D V →ₗ[ℂ] Ambient D W ⧸ relations D W,
      normalized D h L :=
  ⟨quotientMap D h,quotientMap_apply D h,quotientMap_unique D h⟩

end CodexAIGC.DivisorialRestriction
