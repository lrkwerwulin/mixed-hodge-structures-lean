import CodexAIGCDivisorialDlogPole
import CodexAIGCLogarithmicWedgeClosure
import CodexAIGCSimplePoleCoefficient
import CodexAIGCCh04DivisorialLogCore
import CodexAIGCHolomorphicFunctionComposition
import CodexAIGCComplexAlternatingWedge
import CodexAIGCAlgebraTensorPair
import CodexAIGCHolomorphicScalarTower
import CodexAIGCHolomorphicRestrictionIdentities
import CodexAIGCQuotientTensorExt
import CodexAIGCDivisorialRestriction
import CodexAIGCNormalizedLinearFunctor
import CodexAIGCLogDifferentialPresheafConstruction
import CodexAIGCStacksLogLocalGenerationProbe
import CodexAIGCMeromorphicFractions
import CodexAIGCAlternatingCoordinateAnalytic
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! Analytic logarithmic Kahler differentials as a quotient of ordinary
analytic one-forms plus O_X tensor_Z M^gp by d(alpha(m))=alpha(m)dlog(m).
The ordinary summand is the analytic cotangent module, not unrestricted
algebraic differentials of the abstract holomorphic function algebra. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter
open scoped Topology
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

instance logarithmicFormsRationalModule {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ) :
    Module ℚ (LogarithmicForm D V p) :=
  Module.compHom _ (algebraMap ℚ ℂ)

def divisorInverse {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (m : divisorialSubmonoid D V) :
    HolomorphicFunction X (V ⊓ D.openComplement) :=
  ⟨fun x => (m.val.val ⟨x.val,x.property.1⟩)⁻¹, by
    exact (HolomorphicFunctionComposition.map X (V ⊓ D.openComplement)
      (functionRestrict X inf_le_left m.val) Inv.inv
      (fun x => analyticAt_inv (m.property ⟨x.val, x.property.1⟩ x.property.2))).property⟩

def dlogDivisorialValue {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (m : divisorialSubmonoid D V) :
    LogarithmicForm D V 1 :=
  ⟨coefficientFormMultiply X (V ⊓ D.openComplement) 1 (divisorInverse D V m)
    (formRestrict X Set.inter_subset_left 1 (holomorphicFunctionDerivative X V m.val)),
    by
      have hg (y : (V ⊓ D.openComplement : Opens X.space)) :
          (divisorInverse D V m).val y = (m.val.val ⟨y.val, y.property.1⟩)⁻¹ := rfl
      change HasSimplePole D V 1 (CodexAIGC.DivisorialDlogCoordinates.raw m.val (divisorInverse D V m)) ∧
        HasSimplePole D V 2 (formDerivative X (V ⊓ D.openComplement : Opens X.space) 1
          (CodexAIGC.DivisorialDlogCoordinates.raw m.val (divisorInverse D V m)))
      refine ⟨CodexAIGC.DivisorialDlogPole.pole m.val (divisorInverse D V m) hg m.property, ?_⟩
      rw [CodexAIGC.DivisorialDlogCoordinates.closed m.val (divisorInverse D V m) hg m.property]
      simpa only [map_zero] using ((logarithmicFormSubmodule D V 1).zero_mem).2⟩

private theorem dlogDivisorial_mul {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (m n : divisorialSubmonoid D V) :
    dlogDivisorialValue D V (m * n) = dlogDivisorialValue D V m + dlogDivisorialValue D V n := by
  classical
  let U := V ⊓ D.openComplement
  let f (a : divisorialSubmonoid D V) := (dlogDivisorialValue D V a).val
  have hformula (a : divisorialSubmonoid D V) (e : Chart X) (z : Coordinates X)
      (hz : z ∈ chartDomain X U e) :
      (f a).val e z = CodexAIGC.DlogProductRule.value
        (CodexAIGC.HolomorphicCoordinateFunctions.value e V a.val) z :=
    CodexAIGC.DivisorialDlogCoordinates.formula a.val (divisorInverse D V a) (fun _ => rfl) e z hz
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  change (f (m * n)).val e z = (f m).val e z + (f n).val e z
  by_cases hz : z ∈ chartDomain X U e
  · simp only [hformula _ _ _ hz]
    let q (a : divisorialSubmonoid D V) := CodexAIGC.HolomorphicCoordinateFunctions.value e V a.val
    have hzV : z ∈ chartDomain X V e := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
    have he : q (m*n) =ᶠ[𝓝 z] (fun w => q m w * q n w) := by
      filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hzV] with w hw
      dsimp only [q]
      rw [CodexAIGC.HolomorphicCoordinateFunctions.value_from_coordinates e V (m*n).val w hw,
        CodexAIGC.HolomorphicCoordinateFunctions.value_from_coordinates e V m.val w hw,
        CodexAIGC.HolomorphicCoordinateFunctions.value_from_coordinates e V n.val w hw]
      rfl
    have han (a : divisorialSubmonoid D V) : q a z ≠ 0 := by
      dsimp only [q]
      rw [CodexAIGC.HolomorphicCoordinateFunctions.value_from_coordinates e V a.val z hzV]
      exact a.property _ (interior_subset hz.2).2
    change CodexAIGC.DlogProductRule.value (q (m*n)) z = _
    rw [CodexAIGC.DlogProductRule.congr he]
    exact CodexAIGC.DlogProductRule.mul (q m) (q n) z
      (CodexAIGC.HolomorphicCoordinateFunctions.value_analytic e V m.val z hzV).differentiableAt
      (CodexAIGC.HolomorphicCoordinateFunctions.value_analytic e V n.val z hzV).differentiableAt
      (han m) (han n)
  · rw [(f (m*n)).property.1.1 e z hz, (f m).property.1.1 e z hz,
      (f n).property.1.1 e z hz, add_zero]

theorem exists_dlogGroupRaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) :
    ∃! g : DivisorialGroupRaw D V →ₗ[ℤ] LogarithmicForm D V 1,
      ∀ m : divisorialSubmonoid D V,
        g (Additive.ofMul (Algebra.GrothendieckGroup.of m)) =
          dlogDivisorialValue D V m := by
  let A := LogarithmicForm D V 1
  let f : divisorialSubmonoid D V →* Multiplicative A := {
    toFun := fun a => Multiplicative.ofAdd (dlogDivisorialValue D V a)
    map_one' := by
      have h := dlogDivisorial_mul D V 1 1
      rw [one_mul] at h
      change dlogDivisorialValue D V (1 : divisorialSubmonoid D V) = 0
      apply add_left_cancel (a := dlogDivisorialValue D V 1)
      exact h.symm.trans (add_zero _).symm
    map_mul' := dlogDivisorial_mul D V }
  let L := Algebra.GrothendieckGroup.lift
    (M := divisorialSubmonoid D V) (G := Multiplicative A)
  let g : DivisorialGroupRaw D V →ₗ[ℤ] A :=
    (L f).toAdditive.toIntLinearMap
  have hg (m : divisorialSubmonoid D V) :
      g (Additive.ofMul (Algebra.GrothendieckGroup.of m)) = dlogDivisorialValue D V m :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun (L.symm_apply_apply f) m)
  refine ⟨g, hg, ?_⟩
  intro g' hg'
  have h : g'.toAddMonoidHom.toMultiplicative = L f := by
    apply L.symm.injective
    rw [L.symm_apply_apply]
    apply MonoidHom.ext
    intro m
    exact congrArg Multiplicative.ofAdd (hg' m)
  apply LinearMap.ext
  intro a
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h (Additive.toMul a))

def dlogGroupRaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) :=
  Classical.choose (exists_dlogGroupRaw D V)

theorem exists_dlogRationalRaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) :
    ∃! g : DivisorialGroupRationalRaw D V →ₗ[ℚ] LogarithmicForm D V 1,
      ∀ (r : ℚ) (y : DivisorialGroupRaw D V),
        g (r ⊗ₜ[ℤ] y) = (r : ℂ) • dlogGroupRaw D V y := by
  let L : DivisorialGroupRationalRaw D V →ₗ[ℚ] LogarithmicForm D V 1 :=
    CodexAIGC.AlgebraTensorPair.tensor (K := ℚ) (A := ℚ) (dlogGroupRaw D V)
  have hL (r : ℚ) (y : DivisorialGroupRaw D V) :
      L (r ⊗ₜ[ℤ] y) = (r : ℂ) • dlogGroupRaw D V y := rfl
  refine ⟨L,hL,?_⟩
  intro G hG
  apply TensorProduct.AlgebraTensorModule.ext
  intro r y
  exact (hG r y).trans (hL r y).symm

def dlogRationalRaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) :=
  Classical.choose (exists_dlogRationalRaw D V)

def logCoefficientMultiply {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) (f : HolomorphicFunction X V)
    (a : LogarithmicForm D V p) : LogarithmicForm D V p :=
  ⟨coefficientFormMultiply X (V ⊓ D.openComplement) p
    (functionRestrict X inf_le_left f) a.val, by exact CodexAIGC.SimplePoleCoefficient.logarithmic D V p f a.val a.property⟩

def holomorphicWedge (X : AnalyticManifold) (V : Opens X.space) {p q : ℕ}
    (a : HolomorphicForm X V p) (b : HolomorphicForm X V q) :
    HolomorphicForm X V (p+q) :=
  ⟨fun e z => localWedge X (a.val e z) (b.val e z), by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro e z hz
      change localWedge X (a.val e z) (b.val e z) = 0
      rw [a.property.1.1 e z hz,b.property.1.1 e z hz]
      ext v
      simp [localWedge_apply,wedgeValue]
    · intro e f x hx he hf v
      rw [localWedge_apply,localWedge_apply]
      unfold wedgeValue
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      rw [a.property.1.2 e f x hx he hf (fun i => v (s (Fin.castAdd q i))),
        b.property.1.2 e f x hx he hf (fun j => v (s (Fin.natAdd p j)))]
    · intro e z hz
      have hw (u : Alt X p) (v : Alt X q) :
          localWedge X u v = CodexAIGC.ComplexAlternatingWedge.wedge u v := by
        ext w
        exact (localWedge_apply X u v w).trans
          (CodexAIGC.ComplexAlternatingWedge.wedge_apply u v w).symm
      have h := (CodexAIGC.ComplexAlternatingWedge.analyticAt p q (a.val e z,b.val e z)).comp₂
        (a.property.2 e z hz) (b.property.2 e z hz)
      simpa only [hw] using h⟩

def logarithmicWedge {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) {p q : ℕ}
    (a : LogarithmicForm D V p) (b : LogarithmicForm D V q) :
    LogarithmicForm D V (p+q) :=
  ⟨holomorphicWedge X (V ⊓ D.openComplement) a.val b.val,
    CodexAIGC.LogarithmicWedgeClosure.closed D V a b _ (fun _ _ => rfl)⟩

abbrev LogDifferentialAmbient {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) :=
  HolomorphicForm X V 1 × (HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V)

instance logDifferentialAmbientAddCommGroup {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    AddCommGroup (LogDifferentialAmbient D V) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The C-span of all O-multiples of the defining relations is exactly
the O-submodule of relations; this presentation avoids a diamond of scalar
instances and retains the complete O-linearity relation. -/
def logDifferentialRelations {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    Submodule ℂ (LogDifferentialAmbient D V) :=
  Submodule.span ℂ (Set.range (fun z :
    HolomorphicFunction X V × divisorialSubmonoid D V =>
      (coefficientFormMultiply X V 1 z.1 (holomorphicFunctionDerivative X V z.2.val),
        -((z.1 * z.2.val) ⊗ₜ[ℤ]
          Additive.ofMul (Algebra.GrothendieckGroup.of z.2)))))

abbrev LogDifferentialRaw {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :=
  LogDifferentialAmbient D V ⧸ logDifferentialRelations D V

/-- The defining quotient map; relations include every O-multiple. -/
def logDifferentialClass {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    LogDifferentialAmbient D V →ₗ[ℂ] LogDifferentialRaw D V :=
  (logDifferentialRelations D V).mkQ

theorem logDifferential_universal {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (HolomorphicFunction X V) N]
    [IsScalarTower ℂ (HolomorphicFunction X V) N]
    (a : HolomorphicForm X V 1 →ₗ[HolomorphicFunction X V] N)
    (b : DivisorialGroupRaw D V →ₗ[ℤ] N)
    (h : ∀ m : divisorialSubmonoid D V,
      a (holomorphicFunctionDerivative X V m.val) =
        m.val • b (Additive.ofMul (Algebra.GrothendieckGroup.of m))) :
    ∃! L : LogDifferentialRaw D V →ₗ[ℂ] N,
      ∀ (w : HolomorphicForm X V 1) (f : HolomorphicFunction X V)
        (g : DivisorialGroupRaw D V),
        L (logDifferentialClass D V (w, f ⊗ₜ[ℤ] g)) = a w + f • b g := by
  letI := holomorphicFormModuleFunctions X V 1
  letI : SMul (HolomorphicFunction X V) (HolomorphicForm X V 1) :=
    ⟨coefficientFormMultiply X V 1⟩
  letI : IsScalarTower ℂ (HolomorphicFunction X V) (HolomorphicForm X V 1) :=
    CodexAIGC.HolomorphicScalarTower.scalarTower X V 1
  let α : HolomorphicForm X V 1 →ₗ[ℂ] N := a.restrictScalars ℂ
  let β : (HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V) →ₗ[ℂ] N :=
    CodexAIGC.AlgebraTensorPair.tensor (K := ℂ) (A := HolomorphicFunction X V) b
  have hker : logDifferentialRelations D V ≤
      LinearMap.ker (α.coprod β) := by
    unfold logDifferentialRelations
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f,m⟩,rfl⟩
    have ha : a (coefficientFormMultiply X V 1 f (holomorphicFunctionDerivative X V m.val)) =
        (f * m.val) • b (Additive.ofMul (Algebra.GrothendieckGroup.of m)) :=
      (a.map_smul f (holomorphicFunctionDerivative X V m.val)).trans
        ((congrArg (fun n : N => f • n) (h m)).trans (smul_smul f m.val _))
    have hb0 : β ((f*m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m)) =
        (f*m.val) • b (Additive.ofMul (Algebra.GrothendieckGroup.of m)) :=
      CodexAIGC.AlgebraTensorPair.tensor_tmul (K := ℂ) (A := HolomorphicFunction X V) b _ _
    have hb : β (-((f*m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m))) =
        -((f*m.val) • b (Additive.ofMul (Algebra.GrothendieckGroup.of m))) :=
      (map_neg β _).trans (congrArg Neg.neg hb0)
    change a (coefficientFormMultiply X V 1 f (holomorphicFunctionDerivative X V m.val)) +
      β (-((f*m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m))) = 0
    exact (congrArg₂ (· + ·) ha hb).trans (add_neg_cancel _)
  let P := logDifferentialRelations D V
  let L : LogDifferentialRaw D V →ₗ[ℂ] N := P.liftQ (α.coprod β) hker
  have hLc : L.comp P.mkQ = α.coprod β := P.liftQ_mkQ (α.coprod β) hker
  have hL (w : HolomorphicForm X V 1) (f : HolomorphicFunction X V) (g : DivisorialGroupRaw D V) :
      L (logDifferentialClass D V (w,f ⊗ₜ[ℤ] g)) = a w + f • b g := by
    change (L.comp P.mkQ) (w,f ⊗ₜ[ℤ] g) = a w + f • b g
    rw [hLc]
    rfl
  refine ⟨L,hL,?_⟩
  intro u hu
  have he : u.comp P.mkQ = L.comp P.mkQ :=
    CodexAIGC.AlgebraTensorPair.pair_ext
      (fun w f g => (hu w f g).trans (hL w f g).symm)
  apply LinearMap.ext
  intro q
  obtain ⟨z,rfl⟩ := P.mkQ_surjective q
  exact LinearMap.congr_fun he z

theorem exists_logDifferentialComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    ∃! L : LogDifferentialRaw D V →ₗ[ℂ] LogarithmicForm D V 1,
      ∀ (w : HolomorphicForm X V 1) (f : HolomorphicFunction X V)
        (g : DivisorialGroupRaw D V),
        L (logDifferentialClass D V (w,f ⊗ₜ[ℤ] g)) =
          ordinaryToLogSections D V 1 w +
            logCoefficientMultiply D V 1 f (dlogGroupRaw D V g) := by
  let U : Opens X.space := V ⊓ D.openComplement
  let h : U ≤ V := inf_le_left
  let R := HolomorphicFunction X V
  let F := HolomorphicForm X U 1
  let A := LogarithmicForm D V 1
  letI : Module R F := Module.compHom F (functionRestrict X h).toRingHom
  let S : Submodule R F :=
    { toAddSubmonoid := (logarithmicFormSubmodule D V 1).toAddSubmonoid
      smul_mem' := by
        intro f b hb
        exact CodexAIGC.SimplePoleCoefficient.logarithmic D V 1 f b hb }
  letI : Module R A := S.module
  letI : IsScalarTower ℂ R A := ⟨by
    intro r f b
    apply Subtype.ext
    change coefficientFormMultiply X U 1 (functionRestrict X h (r • f)) b.val =
      r • coefficientFormMultiply X U 1 (functionRestrict X h f) b.val
    have hf : functionRestrict X h (r • f) = r • functionRestrict X h f := rfl
    rw [hf]
    exact (CodexAIGC.HolomorphicScalarTower.scalarTower X U 1).smul_assoc
      r (functionRestrict X h f) b.val⟩
  let a : HolomorphicForm X V 1 →ₗ[R] A :=
    { toFun := ordinaryToLogSections D V 1
      map_add' := map_add (ordinaryToLogSections D V 1)
      map_smul' := by
        intro f b
        apply Subtype.ext
        exact CodexAIGC.HolomorphicRestrictionIdentities.coefficient_restrict X h 1 f b }
  have hrel (m : divisorialSubmonoid D V) :
      a (holomorphicFunctionDerivative X V m.val) =
        logCoefficientMultiply D V 1 m.val (dlogGroupRaw D V (Additive.ofMul (Algebra.GrothendieckGroup.of m))) := by
    have hg := (Classical.choose_spec (exists_dlogGroupRaw D V)).1 m
    change dlogGroupRaw D V (Additive.ofMul (Algebra.GrothendieckGroup.of m)) =
      dlogDivisorialValue D V m at hg
    rw [hg]
    apply Subtype.ext
    let b := formRestrict X (show (U : Set X.space) ⊆ V from h) 1
      (holomorphicFunctionDerivative X V m.val)
    let mU := functionRestrict X h m.val
    let inv := divisorInverse D V m
    have hmi : mU * inv = 1 := by
      apply Subtype.ext
      funext y
      exact mul_inv_cancel₀ (m.property ⟨y.val, y.property.1⟩ y.property.2)
    change b = coefficientFormMultiply X U 1 mU (coefficientFormMultiply X U 1 inv b)
    let inst := holomorphicFormModuleFunctions X U 1
    have hh : coefficientFormMultiply X U 1 (mU * inv) b =
        coefficientFormMultiply X U 1 mU (coefficientFormMultiply X U 1 inv b) :=
      inst.mul_smul mU inv b
    rw [hmi] at hh
    exact (inst.one_smul b).symm.trans hh
  exact logDifferential_universal D V A a (dlogGroupRaw D V) hrel

def logDifferentialComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :=
  Classical.choose (exists_logDifferentialComparison D V)

/-- Restriction is the unique map agreeing with restriction of ordinary forms
and with the actual group-completion restriction on every logarithmic generator. -/
theorem exists_logDifferentialRestriction {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) {V W : Opens X.space} (h : W ≤ V) :
    ∃! L : LogDifferentialRaw D V →ₗ[ℂ] LogDifferentialRaw D W,
      ∀ (w : HolomorphicForm X V 1) (f : HolomorphicFunction X V)
        (g : DivisorialGroupRaw D V),
        L (logDifferentialClass D V (w,f ⊗ₜ[ℤ] g)) =
          logDifferentialClass D W
            (formRestrict X h 1 w, (functionRestrict X h f) ⊗ₜ[ℤ]
              (((groupCompletionPresheaf (divisorialMonoidSheaf D)).map
                (homOfLE h).op).hom g)) := by
  exact CodexAIGC.DivisorialRestriction.exists_quotientMap D h

def logDifferentialPresheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    TopCat.Presheaf (ModuleCat ℂ) X.space :=
  CodexAIGC.LogDifferentialPresheafConstruction.functor D
    (fun h => Classical.choose (exists_logDifferentialRestriction D h))
    (fun h => (Classical.choose_spec (exists_logDifferentialRestriction D h)).1)


def logarithmicKahlerSheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    ModuleSheaf ℂ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).obj
    (logDifferentialPresheaf D)

private theorem formRestrict_twice {X : AnalyticManifold} {S T U : Set X.space}
    (hst : T ⊆ S) (htu : U ⊆ T) (p : ℕ) (a : HolomorphicForm X S p) :
    formRestrict X htu p (formRestrict X hst p a) =
      formRestrict X (htu.trans hst) p a := by
  apply Subtype.ext
  funext e z
  change (if z ∈ chartDomain X U e then
    (if z ∈ chartDomain X T e then a.val e z else 0) else 0) =
      (if z ∈ chartDomain X U e then a.val e z else 0)
  by_cases hz : z ∈ chartDomain X U e
  · have ht : z ∈ chartDomain X T e := ⟨hz.1, interior_mono htu hz.2⟩
    simp only [if_pos hz, if_pos ht]
  · simp only [if_neg hz]

section LogDifferentialRestriction
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
variable {V W : Opens X.space} (h : W ≤ V)

private theorem ordinaryToLogSections_restrict (a : HolomorphicForm X V 1) :
    (logFormRestrict D h 1) (ordinaryToLogSections D V 1 a) =
      ordinaryToLogSections D W 1 (formRestrict X h 1 a) := by
  let hv : V ⊓ D.openComplement ≤ V := inf_le_left
  let hw : W ⊓ D.openComplement ≤ W := inf_le_left
  let hp : W ⊓ D.openComplement ≤ V ⊓ D.openComplement := inf_le_inf_right _ h
  apply Subtype.ext
  change formRestrict X hp 1 (formRestrict X hv 1 a) =
      formRestrict X hw 1 (formRestrict X h 1 a)
  rw [formRestrict_twice hv hp, formRestrict_twice h hw]

private theorem logCoefficientMultiply_restrict (f : HolomorphicFunction X V)
    (a : LogarithmicForm D V 1) :
    (logFormRestrict D h 1) (logCoefficientMultiply D V 1 f a) =
      logCoefficientMultiply D W 1 (functionRestrict X h f) (logFormRestrict D h 1 a) := by
  let hv : V ⊓ D.openComplement ≤ V := inf_le_left
  let hw : W ⊓ D.openComplement ≤ W := inf_le_left
  let hp : W ⊓ D.openComplement ≤ V ⊓ D.openComplement := inf_le_inf_right _ h
  apply Subtype.ext
  change formRestrict X hp 1 (coefficientFormMultiply X (V ⊓ D.openComplement) 1
      (functionRestrict X hv f) a.val) =
    coefficientFormMultiply X (W ⊓ D.openComplement) 1
      (functionRestrict X hw (functionRestrict X h f)) (formRestrict X hp 1 a.val)
  rw [CodexAIGC.HolomorphicRestrictionIdentities.coefficient_restrict X hp]
  rfl

private theorem dlogDivisorialValue_restrict (m : divisorialSubmonoid D V) :
    (logFormRestrict D h 1) (dlogDivisorialValue D V m) =
      dlogDivisorialValue D W (CodexAIGC.DivisorialRestriction.monoidMap D h m) := by
  let hv : V ⊓ D.openComplement ≤ V := inf_le_left
  let hw : W ⊓ D.openComplement ≤ W := inf_le_left
  let hp : W ⊓ D.openComplement ≤ V ⊓ D.openComplement := inf_le_inf_right _ h
  apply Subtype.ext
  let n := CodexAIGC.DivisorialRestriction.monoidMap D h m
  change formRestrict X hp 1 (coefficientFormMultiply X (V ⊓ D.openComplement) 1
      (divisorInverse D V m) (formRestrict X hv 1 (holomorphicFunctionDerivative X V m.val))) =
    coefficientFormMultiply X (W ⊓ D.openComplement) 1 (divisorInverse D W n)
      (formRestrict X hw 1 (holomorphicFunctionDerivative X W n.val))
  rw [CodexAIGC.HolomorphicRestrictionIdentities.coefficient_restrict X hp]
  have hi : functionRestrict X hp (divisorInverse D V m) = divisorInverse D W n := rfl
  have hn : n.val = functionRestrict X h m.val := CodexAIGC.DivisorialRestriction.monoidMap_val D h m
  rw [hi, formRestrict_twice hv hp, hn, ← CodexAIGC.HolomorphicRestrictionIdentities.derivative_restrict X h,
    formRestrict_twice h hw]

private theorem dlogGroupRaw_restrict (g : DivisorialGroupRaw D V) :
    (logFormRestrict D h 1) (dlogGroupRaw D V g) = dlogGroupRaw D W (CodexAIGC.DivisorialRestriction.groupMap D h g) := by
  let A := LogarithmicForm D W 1
  let u : DivisorialGroupRaw D V →ₗ[ℤ] A := ((logFormRestrict D h 1).restrictScalars ℤ).comp (dlogGroupRaw D V)
  let v : DivisorialGroupRaw D V →ₗ[ℤ] A :=
    (dlogGroupRaw D W).comp (CodexAIGC.DivisorialRestriction.groupMap D h)
  have he : u.toAddMonoidHom.toMultiplicative = v.toAddMonoidHom.toMultiplicative := by
    apply (Algebra.GrothendieckGroup.lift (M := divisorialSubmonoid D V) (G := Multiplicative A)).symm.injective
    apply MonoidHom.ext
    intro m
    apply Multiplicative.toAdd.injective
    change (logFormRestrict D h 1) (dlogGroupRaw D V (Additive.ofMul (Algebra.GrothendieckGroup.of m))) =
      dlogGroupRaw D W (CodexAIGC.DivisorialRestriction.groupMap D h
        (Additive.ofMul (Algebra.GrothendieckGroup.of m)))
    rw [CodexAIGC.DivisorialRestriction.groupMap_of D h]
    exact ((congrArg (logFormRestrict D h 1) ((Classical.choose_spec (exists_dlogGroupRaw D V)).1 m)).trans
      (dlogDivisorialValue_restrict D h m)).trans
        ((Classical.choose_spec (exists_dlogGroupRaw D W)).1 _).symm
  change u g = v g
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he (Additive.toMul g))

end LogDifferentialRestriction

def logarithmicKahlerComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    logarithmicKahlerSheaf D ⟶ logarithmicFormSheaf D 1 :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map {
    app := fun V => ModuleCat.ofHom (logDifferentialComparison D V.unop)
    naturality := by
      intro U W f
      let V := U.unop
      let T := W.unop
      let h : T ≤ V := leOfHom f.unop
      apply ModuleCat.hom_ext
      apply CodexAIGC.QuotientTensorExt.ext
        (K := ℂ) (A := HolomorphicFunction X V) (M := HolomorphicForm X V 1)
        (G := DivisorialGroupRaw D V) (N := LogarithmicForm D T 1) (logDifferentialRelations D V)
      intro w a g
      let q := logDifferentialClass D V (w, a ⊗ₜ[ℤ] g)
      let R := Classical.choose (exists_logDifferentialRestriction D h)
      let G := CodexAIGC.DivisorialRestriction.groupMap D h
      change logDifferentialComparison D T (R q) =
        logFormRestrict D h 1 (logDifferentialComparison D V q)
      have hR : R q = logDifferentialClass D T
          (formRestrict X h 1 w, functionRestrict X h a ⊗ₜ[ℤ] G g) :=
        (Classical.choose_spec (exists_logDifferentialRestriction D h)).1 w a g
      have hC (O : Opens X.space) (b : HolomorphicForm X O 1) (c : HolomorphicFunction X O)
          (j : DivisorialGroupRaw D O) :
          logDifferentialComparison D O (logDifferentialClass D O (b, c ⊗ₜ[ℤ] j)) =
            ordinaryToLogSections D O 1 b + logCoefficientMultiply D O 1 c (dlogGroupRaw D O j) :=
        (Classical.choose_spec (exists_logDifferentialComparison D O)).1 b c j
      dsimp only [q]
      change logDifferentialComparison D T (R q) = _
      rw [hR, hC, show logDifferentialComparison D V q = _ from hC V w a g, map_add,
        ordinaryToLogSections_restrict D h, logCoefficientMultiply_restrict D h, dlogGroupRaw_restrict D h] }


end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

section CodexAIGCLogarithmicOneFormCoefficientsProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.LogarithmicOneFormCoefficients

/-- Analytic coefficients of the coordinate log basis. A branch coordinate has
basis form dlog(z_i), and every other coordinate has basis form dz_i. -/
theorem analytic {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (a : LogarithmicForm D V 1)
    (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∃ q : Fin X.dimension → Coordinates X → ℂ,
      (∀ i, AnalyticAt ℂ (q i) (c.chart.val x)) ∧
      ∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 → ∀ i,
        a.val.val c.chart z (fun _ => Pi.single i 1) =
          if i ∈ StacksLogLocalGenerationProbe.branches c then (z i)⁻¹ * q i z else q i z := by
  classical
  let S := StacksLogLocalGenerationProbe.branches c
  obtain ⟨B, _, hB, hcoeff⟩ :=
    StacksLogLocalGenerationProbe.coefficient_divisibility D V 1 a x hx c
  choose q hq hq' using fun i : Fin X.dimension => hcoeff (fun _ => i)
  refine ⟨q, hq, ?_⟩
  filter_upwards [hB, Filter.eventually_all.mpr hq'] with z hB hz
  intro hne i
  let aᵢ := a.val.val c.chart z (fun _ => Pi.single i 1)
  have hBA : B z (fun _ => Pi.single i 1) = localEquation c z * aᵢ :=
    congrArg (fun A : Alt X 1 => A (fun _ => Pi.single i 1)) (hB hne)
  have hS : (∏ j ∈ S, z j) = localEquation c z :=
    StacksLogLocalGenerationProbe.product_branches c z
  have hnS : ∀ j ∈ S, z j ≠ 0 := Finset.prod_ne_zero_iff.mp (hS ▸ hne)
  have hs : S.filter (fun j => j ∉ Set.range (fun _ : Fin 1 => i)) = S.erase i := by
    ext j
    simp [and_comm]
  have hqz : B z (fun _ => Pi.single i 1) = (∏ j ∈ S.erase i, z j) * q i z := by
    exact (hz i).trans (congrArg (fun T : Finset (Fin X.dimension) =>
      (∏ j ∈ T, z j) * q i z) hs)
  change aᵢ = if i ∈ S then _ else _
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have he : (∏ j ∈ S.erase i, z j) * z i = localEquation c z :=
      (Finset.prod_erase_mul S (fun j => z j) hi).trans hS
    have hpn : (∏ j ∈ S.erase i, z j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j hj => hnS j (Finset.mem_of_mem_erase hj))
    have hmul : z i * aᵢ = q i z := by
      apply mul_left_cancel₀ hpn
      rw [← mul_assoc, he, ← hBA, hqz]
    calc
      aᵢ = (z i)⁻¹ * (z i * aᵢ) := by rw [← mul_assoc, inv_mul_cancel₀ (hnS i hi), one_mul]
      _ = (z i)⁻¹ * q i z := by rw [hmul]
  · rw [if_neg hi]
    apply mul_left_cancel₀ hne
    rw [← hBA, hqz, Finset.erase_eq_of_notMem hi, hS]

end CodexAIGC.LogarithmicOneFormCoefficients

#print axioms CodexAIGC.LogarithmicOneFormCoefficients.analytic
end CodexAIGCLogarithmicOneFormCoefficientsProof

section CodexAIGCKahlerCoordinateGeneratorsProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.HolomorphicCoordinateFunctions

namespace CodexAIGC.KahlerCoordinateGenerators

variable {X : AnalyticManifold} (e : Chart X) (W : Opens X.space)
  (hW : (W : Set X.space) ⊆ e.val.source)

def coordinate (i : Fin X.dimension) : HolomorphicFunction X W :=
  fromCoordinates e W hW (fun w => w i) (fun z _ =>
    (ContinuousLinearMap.proj i : Coordinates X →L[ℂ] ℂ).analyticAt z)

private theorem coordinate_germ (i : Fin X.dimension) (z : Coordinates X)
    (hz : z ∈ chartDomain X W e) :
    value e W (coordinate e W hW i) =ᶠ[𝓝 z] fun w => w i := by
  filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
  rw [value_from_coordinates e W _ w hw]
  exact (fromCoordinates_at e W hW (fun y => y i) _ ⟨e.val.symm w, interior_subset hw.2⟩).trans
    (congrArg (fun y : Coordinates X => y i) (e.val.right_inv hw.1))

theorem derivative (i : Fin X.dimension) (z : Coordinates X)
    (hz : z ∈ chartDomain X W e) :
    (holomorphicFunctionDerivative X W (coordinate e W hW i)).val e z =
      RightWedgeAlternatize.one (ContinuousLinearMap.proj i) := by
  rw [DivisorialDlogCoordinates.derivative _ e z hz, (coordinate_germ e W hW i z hz).fderiv_eq]
  have he : fderiv ℂ (fun w : Coordinates X => w i) z = ContinuousLinearMap.proj i :=
    (ContinuousLinearMap.proj i : Coordinates X →L[ℂ] ℂ).hasFDerivAt.fderiv
  rw [he]
  rfl

variable {D : SimpleNormalCrossingDivisor X} {x : X.space}
  (c : AdaptedChart D.component x) (hC : (W : Set X.space) ⊆ c.chart.val.source)

def branch (i : Fin c.branches) : divisorialSubmonoid D W :=
  ⟨coordinate c.chart W hC (Fin.castLE c.branches_le i), by
    intro y hy
    change (coordinate c.chart W hC (Fin.castLE c.branches_le i)).val y ≠ 0
    rw [coordinate, fromCoordinates_at]
    exact Finset.prod_ne_zero_iff.mp (MeromorphicFractions.equation_ne_zero D c (hC y.property) hy)
      i (Finset.mem_univ i)⟩

theorem dlog_branch (i : Fin c.branches) (z : Coordinates X)
    (hz : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart) :
    (dlogDivisorialValue D W (branch W c hC i)).val.val c.chart z =
      dlogCoordinate X (Fin.castLE c.branches_le i) z := by
  let m := branch W c hC i
  change (DivisorialDlogCoordinates.raw (D := D) m.val (divisorInverse D W m)).val c.chart z = _
  rw [DivisorialDlogCoordinates.formula m.val (divisorInverse D W m) (fun _ => rfl) c.chart z hz]
  have hW' : z ∈ chartDomain X W c.chart :=
    ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  exact (DlogProductRule.congr (coordinate_germ c.chart W hC _ z hW')).trans
    (DlogChartChange.coordinate_value _ z)

end CodexAIGC.KahlerCoordinateGenerators

#print axioms CodexAIGC.KahlerCoordinateGenerators.derivative
#print axioms CodexAIGC.KahlerCoordinateGenerators.dlog_branch
end CodexAIGCKahlerCoordinateGeneratorsProof

section CodexAIGCKahlerLocalLiftingProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology TensorProduct
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KahlerLocalLifting

open HolomorphicCoordinateFunctions KahlerCoordinateGenerators

variable {X : AnalyticManifold}

private theorem eq_on_chart {U : Set X.space} (e : Chart X) (hU : U ⊆ e.val.source)
    (a b : HolomorphicForm X U 1) (he : ∀ z ∈ chartDomain X U e, a.val e z = b.val e z) :
    a = b := by
  classical
  apply Subtype.ext
  funext f z
  by_cases hz : z ∈ chartDomain X U f
  · let y := f.val.symm z
    have hye : y ∈ e.val.source := hU (interior_subset hz.2)
    have hez : e.val y ∈ chartDomain X U e := by
      refine ⟨e.val.map_source hye, ?_⟩
      change e.val.symm (e.val y) ∈ interior U
      rw [e.val.left_inv hye]
      exact hz.2
    have h := HolomorphicLocalScalarProduct.scalar_eq_in_chart a b e f y hz.2 hz.2
      hye (f.val.map_target hz.1) 1 (by rw [one_smul]; exact he _ hez)
    simpa only [one_smul, f.val.right_inv hz.1, y] using h
  · rw [a.property.1.1 f z hz, b.property.1.1 f z hz]

private theorem eq_of_coordinate_evaluations (a b : Alt X 1)
    (h : ∀ i : Fin X.dimension, a (fun _ => Pi.single i 1) = b (fun _ => Pi.single i 1)) :
    a = b := by
  let E := ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates X) ℂ (0 : Fin 1)
  let basis := Pi.basisFun ℂ (Fin X.dimension)
  apply E.symm.injective
  apply ContinuousLinearMap.ext
  intro v
  have hb (i : Fin X.dimension) : E.symm a (basis i) = E.symm b (basis i) := by
    change a (fun _ => basis i) = b (fun _ => basis i)
    rw [Pi.basisFun_apply]
    exact h i
  rw [← basis.sum_repr v]
  simp only [map_sum, map_smul, hb]

private theorem evaluate_sum (a : Fin X.dimension → Alt X 1) (i : Fin X.dimension)
    (hv : ∀ j, j ≠ i → a j (fun _ => Pi.single i 1) = 0) :
    (∑ j, a j) (fun _ => Pi.single i 1) = a i (fun _ => Pi.single i 1) := by
  classical
  rw [ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_eq_single i (fun j _ h => hv j h) (fun h => (h (Finset.mem_univ i)).elim)

set_option maxHeartbeats 550000 in
/-- Local preimages for any comparison satisfying the original presentation on generators. -/
theorem local_preimage (D : SimpleNormalCrossingDivisor X)
    (L : ∀ V : Opens X.space, LogDifferentialRaw D V →ₗ[ℂ] LogarithmicForm D V 1)
    (hL : ∀ (V : Opens X.space) (w : HolomorphicForm X V 1) (f : HolomorphicFunction X V)
        (g : DivisorialGroupRaw D V),
        L V (logDifferentialClass D V (w, f ⊗ₜ[ℤ] g)) =
          ordinaryToLogSections D V 1 w + logCoefficientMultiply D V 1 f (dlogGroupRaw D V g))
    (V : Opens X.space) (a : LogarithmicForm D V 1) (x : X.space) (hx : x ∈ V) :
    ∃ (W : Opens X.space) (h : W ≤ V), x ∈ W ∧
      ∃ t : LogDifferentialRaw D W, L W t = logFormRestrict D h 1 a := by
  classical
  let c := Classical.choice (D.adapted x)
  let e := c.chart
  let S := StacksLogLocalGenerationProbe.branches c
  obtain ⟨q, hq, hcoeff⟩ := LogarithmicOneFormCoefficients.analytic D V a x hx c
  have hq' : ∀ᶠ z in 𝓝 (e.val x), ∀ i, AnalyticAt ℂ (q i) z :=
    Filter.eventually_all.mpr (fun i => (hq i).eventually_analyticAt)
  have hloc : ∀ᶠ y in 𝓝 x, y ∈ V ∧ y ∈ e.val.source ∧
      (∀ i, AnalyticAt ℂ (q i) (e.val y)) ∧
        (localEquation c (e.val y) ≠ 0 → ∀ i,
          a.val.val e (e.val y) (fun _ => Pi.single i 1) =
            if i ∈ S then (e.val y i)⁻¹ * q i (e.val y) else q i (e.val y)) := by
    have ht := (e.val.continuousAt c.contains).tendsto
    filter_upwards [V.isOpen.mem_nhds hx, e.val.open_source.mem_nhds c.contains,
      ht.eventually (hq'.and hcoeff)] with y hy hs h
    exact ⟨hy, hs, h⟩
  obtain ⟨U, hU, ho, hxU⟩ := eventually_nhds_iff.mp hloc
  let W : Opens X.space := ⟨U, ho⟩
  have hWV : W ≤ V := fun y hy => (hU y hy).1
  have hW : (W : Set X.space) ⊆ e.val.source := fun y hy => (hU y hy).2.1
  let P : Opens X.space := W ⊓ D.openComplement
  have hp : P ≤ W := inf_le_left
  let hu (i : Fin X.dimension) : AnalyticOnNhd ℂ (q i) (chartDomain X W e) := by
    intro z hz
    have h := (hU (e.val.symm z) (interior_subset hz.2)).2.2.1 i
    rwa [e.val.right_inv hz.1] at h
  let f (i : Fin X.dimension) := fromCoordinates e W hW (q i) (hu i)
  let w (i : Fin X.dimension) := holomorphicFunctionDerivative X W (coordinate e W hW i)
  have hind {i : Fin X.dimension} (h : i ∈ S) :
      ∃ j : Fin c.branches, Fin.castLE c.branches_le j = i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact ⟨j, hj⟩
  let m (i : Fin X.dimension) (hi : i ∈ S) := branch W c hW (Classical.choose (hind hi))
  let t (i : Fin X.dimension) : LogDifferentialRaw D W :=
    if hi : i ∈ S then logDifferentialClass D W (0, f i ⊗ₜ[ℤ]
      Additive.ofMul (Algebra.GrothendieckGroup.of (m i hi)))
    else logDifferentialClass D W (coefficientFormMultiply X W 1 (f i) (w i), 0)
  have ht (i : Fin X.dimension) :
      L W (t i) = if hi : i ∈ S then logCoefficientMultiply D W 1 (f i) (dlogDivisorialValue D W (m i hi))
        else ordinaryToLogSections D W 1 (coefficientFormMultiply X W 1 (f i) (w i)) := by
    by_cases hi : i ∈ S
    · simp only [t, dif_pos hi, hL, map_zero, zero_add]
      have hg := (Classical.choose_spec (exists_dlogGroupRaw D W)).1 (m i hi)
      change dlogGroupRaw D W (Additive.ofMul (Algebra.GrothendieckGroup.of (m i hi))) =
        dlogDivisorialValue D W (m i hi) at hg
      rw [hg]
    · simp only [t, dif_neg hi]
      have hn := hL W (coefficientFormMultiply X W 1 (f i) (w i)) 0 0
      rw [TensorProduct.zero_tmul, map_zero] at hn
      have hm : logCoefficientMultiply D W 1 0 0 = 0 := by
        apply Subtype.ext
        change coefficientFormMultiply X P 1 (functionRestrict X hp 0) 0 = 0
        exact (holomorphicFormModuleFunctions X P 1).smul_zero _
      rw [hm, add_zero] at hn
      exact hn
  refine ⟨W, hWV, hxU, ∑ i, t i, ?_⟩
  rw [map_sum]
  apply Subtype.ext
  apply eq_on_chart e (fun _ hy => hW hy.1)
  intro z hz
  change z ∈ chartDomain X P e at hz
  have hzW : z ∈ chartDomain X W e := ⟨hz.1, interior_mono hp hz.2⟩
  let y := e.val.symm z
  have hcoef := (hU y (interior_subset hzW.2)).2.2.2
  have hne : localEquation c z ≠ 0 := by
    have hn := MeromorphicFractions.equation_ne_zero D c (e.val.map_target hz.1)
      (interior_subset hz.2).2
    rwa [e.val.right_inv hz.1] at hn
  rw [show e.val y = z from e.val.right_inv hz.1] at hcoef
  let k (i : Fin X.dimension) := if i ∈ S then (z i)⁻¹ * q i z else q i z
  let A (i : Fin X.dimension) : Alt X 1 := (L W (t i)).val.val e z
  have hfv (i : Fin X.dimension) :
      HolomorphicCoefficientCalculus.value (f i) e z = q i z := by
    rw [HolomorphicCoefficientCalculus.value, dif_pos hzW]
    exact (fromCoordinates_at e W hW (q i) (hu i) ⟨y, interior_subset hzW.2⟩).trans
      (congrArg (q i) (e.val.right_inv hz.1))
  have hA (i : Fin X.dimension) :
      A i = k i • RightWedgeAlternatize.one (ContinuousLinearMap.proj i) := by
    dsimp only [A]
    rw [ht]
    by_cases hi : i ∈ S
    · rw [dif_pos hi]
      change (coefficientFormMultiply X P 1 (functionRestrict X hp (f i))
        (dlogDivisorialValue D W (m i hi)).val).val e z = _
      have hmul := HolomorphicCoefficientCalculus.multiply_formula (X := X) (V := P) (p := 1)
        (functionRestrict X hp (f i)) (dlogDivisorialValue D W (m i hi)).val e hz
      have hval := HolomorphicCoefficientCalculus.value_restrict (X := X) (V := W) (W := P)
        hp (f i) e hz
      rw [hmul, hval, hfv i]
      have hb := dlog_branch W c hW (Classical.choose (hind hi)) z hz
      change (dlogDivisorialValue D W (m i hi)).val.val e z =
        dlogCoordinate X (Fin.castLE c.branches_le (Classical.choose (hind hi))) z at hb
      rw [Classical.choose_spec (hind hi)] at hb
      rw [hb, show k i = (z i)⁻¹ * q i z from if_pos hi]
      ext v
      change q i z * ((z i)⁻¹ * v 0 i) = ((z i)⁻¹ * q i z) * v 0 i
      ring
    · rw [dif_neg hi]
      change (if z ∈ chartDomain X P e then
        (coefficientFormMultiply X W 1 (f i) (w i)).val e z else 0) = _
      rw [if_pos hz, HolomorphicCoefficientCalculus.multiply_formula (V := W) (p := 1) (f i) (w i) e hzW, hfv i,
        KahlerCoordinateGenerators.derivative e W hW i z hzW, show k i = q i z from if_neg hi]
  change ((∑ i, L W (t i)).val).val e z =
    (if z ∈ chartDomain X P e then a.val.val e z else 0)
  rw [if_pos hz]
  simp only [Submodule.coe_sum, Finset.sum_apply]
  change (∑ i, A i) = a.val.val e z
  apply eq_of_coordinate_evaluations
  intro i
  rw [evaluate_sum A i (fun j hj => by
    rw [hA]
    change k j * (Pi.single i (1 : ℂ) : Coordinates X) j = 0
    simp [Pi.single_apply, hj, Ne.symm hj]), hA]
  have ha : a.val.val e z (fun _ => Pi.single i 1) = k i := hcoef hne i
  rw [ha]
  change k i * (Pi.single i (1 : ℂ) : Coordinates X) i = k i
  simp

end CodexAIGC.KahlerLocalLifting

#print axioms CodexAIGC.KahlerLocalLifting.local_preimage
end CodexAIGCKahlerLocalLiftingProof

section CodexAIGCKahlerDefiningRelationProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace
open scoped TensorProduct
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KahlerDefiningRelation

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {V : Opens X.space}

theorem relation (m : divisorialSubmonoid D V) (f : HolomorphicFunction X V) :
    logDifferentialClass D V
      (coefficientFormMultiply X V 1 f (holomorphicFunctionDerivative X V m.val), 0) =
    logDifferentialClass D V
      (0, (f * m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m)) := by
  let w := coefficientFormMultiply X V 1 f (holomorphicFunctionDerivative X V m.val)
  let t := (f * m.val) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m)
  have h : (w, -t) ∈ logDifferentialRelations D V :=
    Submodule.subset_span ⟨(f, m), rfl⟩
  have he : (w, -t) = ((w, 0) : LogDifferentialAmbient D V) + (-1 : ℂ) • (0, t) := by
    apply Prod.ext
    · change w = w + (-1 : ℂ) • (0 : HolomorphicForm X V 1)
      simp
    · change -t = 0 + (-1 : ℂ) • t
      simp
  have hz : logDifferentialClass D V (w, -t) = 0 := by
    change (w, -t) ∈ LinearMap.ker (logDifferentialRelations D V).mkQ
    rw [Submodule.ker_mkQ]
    exact h
  rw [he, map_add, map_smul, neg_one_smul, add_neg_eq_zero] at hz
  exact hz

theorem unit_elimination (m : divisorialSubmonoid D V)
    (inv : HolomorphicFunction X V) (h : inv * m.val = 1) (f : HolomorphicFunction X V) :
    logDifferentialClass D V
      (0, f ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m)) =
    logDifferentialClass D V
      (coefficientFormMultiply X V 1 (f * inv) (holomorphicFunctionDerivative X V m.val), 0) := by
  have he := relation m (f * inv)
  simpa only [mul_assoc, h, mul_one] using he.symm

end CodexAIGC.KahlerDefiningRelation

#print axioms CodexAIGC.KahlerDefiningRelation.unit_elimination
end CodexAIGCKahlerDefiningRelationProof

section CodexAIGCKahlerDivisorialMonomialsProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KahlerDivisorialMonomials

open HolomorphicCoordinateFunctions KahlerCoordinateGenerators DivisorialRestriction

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {V W : Opens X.space} {x : X.space}

theorem coordinate_at (e : Chart X) (hV : (V : Set X.space) ⊆ e.val.source)
    (i : Fin X.dimension) (y : V) :
    (coordinate e V hV i).val y = e.val y.val i :=
  fromCoordinates_at e V hV (fun z => z i) _ y

theorem coordinate_restrict (e : Chart X) (h : W ≤ V)
    (hV : (V : Set X.space) ⊆ e.val.source) (hW : (W : Set X.space) ⊆ e.val.source)
    (i : Fin X.dimension) :
    functionRestrict X h (coordinate e V hV i) = coordinate e W hW i := by
  apply Subtype.ext
  funext y
  change (coordinate e V hV i).val ⟨y.val, h y.property⟩ = (coordinate e W hW i).val y
  rw [coordinate_at, coordinate_at]

theorem branch_restrict (c : AdaptedChart D.component x) (h : W ≤ V)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (i : Fin c.branches) :
    monoidMap D h (branch V c hV i) = branch W c hW i := by
  apply Subtype.ext
  exact coordinate_restrict c.chart h hV hW (Fin.castLE c.branches_le i)

def unitSection (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (u : (HolomorphicFunction X V)ˣ) : divisorialSubmonoid D V :=
  ⟨u.val, by
    intro y _ hy
    have h := congrArg (fun f : HolomorphicFunction X V => f.val y) u.val_inv
    change u.val.val y * u.inv.val y = (1 : ℂ) at h
    rw [hy, zero_mul] at h
    exact zero_ne_one h⟩

/-- The analytic germ factorization gives an actual factorization of the
restricted divisorial section on a smaller open neighborhood. -/
theorem local_factor (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (m : divisorialSubmonoid D V) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∃ (U : Opens X.space) (h : U ≤ V) (hC : (U : Set X.space) ⊆ c.chart.val.source),
      x ∈ U ∧ ∃ (k : Fin c.branches → ℕ) (u : (HolomorphicFunction X U)ˣ),
        monoidMap D h m = (∏ i, branch U c hC i ^ k i) * unitSection D U u := by
  classical
  let e := c.chart
  obtain ⟨k, u, ha, hn, hf⟩ :=
    DivisorialMeromorphicInverse.chart_factor D V m.val m.property ⟨x,hx⟩ c
  have hlocal : ∀ᶠ y in 𝓝 x, y ∈ V ∧ y ∈ e.val.source ∧
      AnalyticAt ℂ u (e.val y) ∧ u (e.val y) ≠ 0 ∧
      value e V m.val (e.val y) =
        (∏ i : Fin c.branches, e.val y (Fin.castLE c.branches_le i) ^ k i) * u (e.val y) := by
    have h := (e.val.continuousAt c.contains).tendsto
    filter_upwards [V.isOpen.mem_nhds hx, e.val.open_source.mem_nhds c.contains,
      h.eventually (ha.eventually_analyticAt.and ((ha.continuousAt.eventually_ne hn).and hf))]
      with y hy hs hy'
    exact ⟨hy, hs, hy'⟩
  obtain ⟨T, hT, ho, hxT⟩ := eventually_nhds_iff.mp hlocal
  let U : Opens X.space := ⟨T, ho⟩
  have h : U ≤ V := fun y hy => (hT y hy).1
  have hC : (U : Set X.space) ⊆ e.val.source := fun y hy => (hT y hy).2.1
  have hU (z : Coordinates X) (hz : z ∈ chartDomain X U e) :
      AnalyticAt ℂ u z ∧ u z ≠ 0 := by
    have hh := (hT (e.val.symm z) (interior_subset hz.2)).2.2
    rw [e.val.right_inv hz.1] at hh
    exact ⟨hh.1, hh.2.1⟩
  let f : HolomorphicFunction X U := fromCoordinates e U hC u (fun z hz => (hU z hz).1)
  let g : HolomorphicFunction X U := fromCoordinates e U hC (fun z => (u z)⁻¹)
    (fun z hz => (hU z hz).1.inv (hU z hz).2)
  have hf' (y : U) : f.val y = u (e.val y.val) := fromCoordinates_at e U hC u _ y
  have hg' (y : U) : g.val y = (u (e.val y.val))⁻¹ := fromCoordinates_at e U hC _ _ y
  let a : (HolomorphicFunction X U)ˣ := ⟨f, g,
    by
      apply Subtype.ext
      funext y
      change f.val y * g.val y = (1 : ℂ)
      rw [hf', hg', mul_inv_cancel₀ (hT y.val y.property).2.2.2.1],
    by
      apply Subtype.ext
      funext y
      change g.val y * f.val y = (1 : ℂ)
      rw [hf', hg', inv_mul_cancel₀ (hT y.val y.property).2.2.2.1]⟩
  refine ⟨U, h, hC, hxT, k, a, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext y
  let ev : divisorialSubmonoid D U →* ℂ :=
    { toFun := fun b => b.val.val y
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  change m.val.val ⟨y.val,h y.property⟩ =
    ev ((∏ i, branch U c hC i ^ k i) * unitSection D U a)
  rw [map_mul, map_prod]
  have hpow (i : Fin c.branches) : ev (branch U c hC i ^ k i) =
      e.val y.val (Fin.castLE c.branches_le i) ^ k i := by
    rw [map_pow]
    change (coordinate e U hC (Fin.castLE c.branches_le i)).val y ^ k i = _
    rw [coordinate_at]
  simp only [hpow]
  change m.val.val ⟨y.val,h y.property⟩ = _ * f.val y
  rw [hf']
  exact (value_at e V m.val ⟨y.val, h y.property⟩ (hC y.property)).symm.trans
    (hT y.val y.property).2.2.2.2

end CodexAIGC.KahlerDivisorialMonomials

#print axioms CodexAIGC.KahlerDivisorialMonomials.local_factor
end CodexAIGCKahlerDivisorialMonomialsProof

section CodexAIGCKahlerChartPresentationProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace
open scoped TensorProduct
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KahlerChartPresentation

open KahlerCoordinateGenerators KahlerDivisorialMonomials DivisorialRestriction

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {V W : Opens X.space} {x : X.space}

def generator (m : divisorialSubmonoid D V) : DivisorialGroupRaw D V :=
  Additive.ofMul (Algebra.GrothendieckGroup.of m)

def terms (c : AdaptedChart D.component x) (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (f : Fin c.branches → HolomorphicFunction X V) :
    HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V :=
  ∑ i, f i ⊗ₜ[ℤ] generator (branch V c hV i)

def presented (c : AdaptedChart D.component x) (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (w : HolomorphicForm X V 1) (f : Fin c.branches → HolomorphicFunction X V) :
    LogDifferentialRaw D V :=
  logDifferentialClass D V (w, terms c hV f)

theorem terms_add (c : AdaptedChart D.component x) (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (f g : Fin c.branches → HolomorphicFunction X V) :
    terms c hV (f + g) = terms c hV f + terms c hV g := by
  simp only [terms, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]

theorem terms_zero (c : AdaptedChart D.component x) (hV : (V : Set X.space) ⊆ c.chart.val.source) :
    terms c hV 0 = 0 := by
  simp only [terms, Pi.zero_apply, TensorProduct.zero_tmul, Finset.sum_const_zero]

theorem class_add (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (w w' : HolomorphicForm X V 1) (t t' : HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V) :
    logDifferentialClass D V (w + w', t + t') =
      logDifferentialClass D V (w, t) + logDifferentialClass D V (w', t') :=
  map_add (logDifferentialClass D V) (w, t) (w', t')

theorem presented_add (c : AdaptedChart D.component x) (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (w w' : HolomorphicForm X V 1) (f f' : Fin c.branches → HolomorphicFunction X V) :
    presented c hV (w + w') (f + f') = presented c hV w f + presented c hV w' f' := by
  unfold presented
  rw [terms_add, class_add]

theorem presented_zero (c : AdaptedChart D.component x) (hV : (V : Set X.space) ⊆ c.chart.val.source) :
    presented c hV 0 0 = 0 := by
  unfold presented
  rw [terms_zero]
  exact map_zero (logDifferentialClass D V)

theorem presented_neg (c : AdaptedChart D.component x) (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (w : HolomorphicForm X V 1) (f : Fin c.branches → HolomorphicFunction X V) :
    presented c hV (-w) (-f) = -presented c hV w f := by
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = presented c hV (-w + w) (-f + f) := (presented_add c hV (-w) w (-f) f).symm
    _ = presented c hV 0 0 := congrArg₂ (presented c hV) (neg_add_cancel w) (neg_add_cancel f)
    _ = 0 := presented_zero c hV

theorem class_restrict (h : W ≤ V) (v : LogDifferentialAmbient D V) :
    quotientMap D h (logDifferentialClass D V v) =
      logDifferentialClass D W (ambientMap D h v) :=
  (relations D V).mapQ_apply (relations D W) (ambientMap D h) (h := relations_stable D h) v

theorem restrict_presented (c : AdaptedChart D.component x) (h : W ≤ V)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (w : HolomorphicForm X V 1) (f : Fin c.branches → HolomorphicFunction X V) :
    quotientMap D h (presented c hV w f) =
      presented c hW (formRestrict X h 1 w) (fun i => functionRestrict X h (f i)) := by
  unfold presented
  rw [class_restrict]
  apply congrArg (logDifferentialClass D W)
  refine Prod.ext rfl ?_
  change tensorMap D h (terms c hV f) = terms c hW _
  simp only [terms, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensorMap_tmul, generator, groupMap_of, branch_restrict, generator]

private theorem tmul_nsmul_swap (f : HolomorphicFunction X V) (g : DivisorialGroupRaw D V) (n : ℕ) :
    f ⊗ₜ[ℤ] (n • g) = (n • f) ⊗ₜ[ℤ] g := by
  let B := TensorProduct.mk ℤ (HolomorphicFunction X V) (DivisorialGroupRaw D V)
  exact (map_nsmul (B f) n g).trans (map_nsmul (B.flip g) n f).symm

/-- The generator of a local monomial times a unit is represented by an
ordinary form and a linear combination of the coordinate logarithms. -/
theorem presented_monomial (c : AdaptedChart D.component x) (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (f : HolomorphicFunction X V) (k : Fin c.branches → ℕ) (u : (HolomorphicFunction X V)ˣ) :
    logDifferentialClass D V
        (0, f ⊗ₜ[ℤ] generator ((∏ i, branch V c hV i ^ k i) * unitSection D V u)) =
      presented c hV
        (coefficientFormMultiply X V 1 (f * u.inv) (holomorphicFunctionDerivative X V u.val))
        (fun i => k i • f) := by
  let m := unitSection D V u
  let w := coefficientFormMultiply X V 1 (f * u.inv) (holomorphicFunctionDerivative X V u.val)
  let t := terms c hV (fun i => k i • f)
  have hg : generator ((∏ i, branch V c hV i ^ k i) * m) =
      (∑ i, k i • generator (branch V c hV i)) + generator m := by
    let G : divisorialSubmonoid D V →* Algebra.GrothendieckGroup (divisorialSubmonoid D V) :=
      Algebra.GrothendieckGroup.of
    change Additive.ofMul (G ((∏ i, branch V c hV i ^ k i) * m)) =
      (∑ i, k i • Additive.ofMul (G (branch V c hV i))) + Additive.ofMul (G m)
    rw [G.map_mul, ofMul_mul, map_prod G, ofMul_prod]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [G.map_pow, ofMul_pow]
  have ht : f ⊗ₜ[ℤ] (∑ i, k i • generator (branch V c hV i)) = t := by
    rw [TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact tmul_nsmul_swap f (generator (branch V c hV i)) (k i)
  have hu : logDifferentialClass D V (0, f ⊗ₜ[ℤ] generator m) = logDifferentialClass D V (w, 0) :=
    KahlerDefiningRelation.unit_elimination m u.inv u.inv_val f
  change logDifferentialClass D V (0, f ⊗ₜ[ℤ] generator ((∏ i, branch V c hV i ^ k i) * m)) =
    logDifferentialClass D V (w, t)
  rw [hg, TensorProduct.tmul_add, ht]
  calc
    _ = logDifferentialClass D V (0, t) + logDifferentialClass D V (0, f ⊗ₜ[ℤ] generator m) :=
      by simpa only [zero_add] using class_add D V 0 0 t (f ⊗ₜ[ℤ] generator m)
    _ = logDifferentialClass D V (w, 0) + logDifferentialClass D V (0, t) := by rw [hu, add_comm]
    _ = logDifferentialClass D V (w, t) := by
      simpa only [add_zero, zero_add] using (class_add D V w 0 0 t).symm

end CodexAIGC.KahlerChartPresentation

#print axioms CodexAIGC.KahlerChartPresentation.presented_monomial
#print axioms CodexAIGC.KahlerChartPresentation.restrict_presented
end CodexAIGCKahlerChartPresentationProof

section CodexAIGCKahlerLocalPresentationProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KahlerLocalPresentation

open KahlerChartPresentation KahlerDivisorialMonomials DivisorialRestriction

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}

def restrict {V W : Opens X.space} (h : W ≤ V) : LogDifferentialRaw D V →ₗ[ℂ] LogDifferentialRaw D W :=
  ((logDifferentialPresheaf D).map (homOfLE h).op).hom

theorem restrict_eq {V W : Opens X.space} (h : W ≤ V) :
    restrict (D := D) h = quotientMap D h := by
  change Classical.choose (exists_logDifferentialRestriction D h) = _
  exact quotientMap_unique D h _ (Classical.choose_spec (exists_logDifferentialRestriction D h)).1

private theorem restrict_class {V W : Opens X.space} (h : W ≤ V)
    (a : LogDifferentialAmbient D V) :
    restrict h (logDifferentialClass D V a) = logDifferentialClass D W (ambientMap D h a) := by
  have he := LinearMap.congr_fun (restrict_eq (D := D) h) (logDifferentialClass D V a)
  exact he.trans (class_restrict h a)

theorem restrict_comp {V U W : Opens X.space} (h : U ≤ V) (k : W ≤ U) (q : LogDifferentialRaw D V) :
    restrict (D := D) (k.trans h) q = restrict k (restrict h q) := by
  let F := logDifferentialPresheaf D
  have ht : (homOfLE h).op ≫ (homOfLE k).op = (homOfLE (k.trans h)).op := Subsingleton.elim _ _
  have he := F.map_comp (homOfLE h).op (homOfLE k).op
  rw [ht] at he
  exact ConcreteCategory.congr_hom he q

private theorem group_generator_difference {V : Opens X.space} (g : DivisorialGroupRaw D V) :
    ∃ a b : divisorialSubmonoid D V, g = generator a - generator b := by
  let S : Submonoid (divisorialSubmonoid D V) := ⊤
  obtain ⟨⟨a, b⟩, he⟩ := (Localization.monoidOf S).surj (Additive.toMul g)
  refine ⟨a, b.val, eq_sub_iff_add_eq.mpr ?_⟩
  change Additive.toMul g * Algebra.GrothendieckGroup.of b.val = Algebra.GrothendieckGroup.of a at he
  exact congrArg Additive.ofMul he

set_option maxHeartbeats 450000 in
/-- Every section of the presentation is, on a smaller open in any adapted chart
at the point, a sum of an ordinary form and the coordinate logarithms. -/
theorem local_presentation {x : X.space} (V : Opens X.space) (q : LogDifferentialRaw D V)
    (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∃ (W : Opens X.space) (h : W ≤ V) (hc : (W : Set X.space) ⊆ c.chart.val.source),
      x ∈ W ∧ ∃ (w : HolomorphicForm X W 1) (f : Fin c.branches → HolomorphicFunction X W),
        restrict h q = presented c hc w f := by
  classical
  let P (q : LogDifferentialRaw D V) := ∃ (W : Opens X.space) (h : W ≤ V)
    (hc : (W : Set X.space) ⊆ c.chart.val.source),
    x ∈ W ∧ ∃ (w : HolomorphicForm X W 1) (f : Fin c.branches → HolomorphicFunction X W),
      restrict h q = presented c hc w f
  have hadd (a b : LogDifferentialRaw D V) (ha : P a) (hb : P b) : P (a+b) := by
    obtain ⟨U, hu, hcu, hxu, w, f, hU⟩ := ha
    obtain ⟨T, ht, hct, hxt, v, g, hT⟩ := hb
    let W := U ⊓ T
    let hWU : W ≤ U := inf_le_left
    let hWT : W ≤ T := inf_le_right
    have hW : W ≤ V := hWU.trans hu
    have hcW : (W : Set X.space) ⊆ c.chart.val.source := fun y hy => hcu (hWU hy)
    have rea : restrict hW a = presented c hcW (formRestrict X hWU 1 w)
        (fun i => functionRestrict X hWU (f i)) := by
      rw [show hW = hWU.trans hu from rfl, restrict_comp hu hWU, hU, restrict_eq]
      exact restrict_presented c hWU hcu hcW w f
    have reb : restrict hW b = presented c hcW (formRestrict X hWT 1 v)
        (fun i => functionRestrict X hWT (g i)) := by
      rw [show hW = hWT.trans ht from Subsingleton.elim _ _, restrict_comp ht hWT, hT, restrict_eq]
      exact restrict_presented c hWT hct hcW v g
    let wW := formRestrict X hWU 1 w + formRestrict X hWT 1 v
    let fW := (fun i => functionRestrict X hWU (f i)) + (fun i => functionRestrict X hWT (g i))
    refine ⟨W, hW, hcW, ⟨hxu,hxt⟩, wW, fW, ?_⟩
    dsimp only [wW, fW]
    rw [map_add, rea, reb, presented_add]
  have hneg (a : LogDifferentialRaw D V) (ha : P a) : P (-a) := by
    obtain ⟨U, hu, hcu, hxu, w, f, he⟩ := ha
    refine ⟨U, hu, hcu, hxu, -w, -f, ?_⟩
    rw [map_neg, he, presented_neg]
  have hw (w : HolomorphicForm X V 1) : P (logDifferentialClass D V (w, 0)) := by
    let U : Opens X.space := V ⊓ ⟨c.chart.val.source, c.chart.val.open_source⟩
    let h : U ≤ V := inf_le_left
    let hc : (U : Set X.space) ⊆ c.chart.val.source := Set.inter_subset_right
    refine ⟨U, h, hc, ⟨hx,c.contains⟩, formRestrict X h 1 w, 0, ?_⟩
    rw [restrict_class (D := D) h (w, 0), presented, terms_zero]
    apply congrArg (logDifferentialClass D U)
    refine Prod.ext rfl ?_
    exact map_zero (tensorMap D h)
  have hgen (f : HolomorphicFunction X V) (m : divisorialSubmonoid D V) :
      P (logDifferentialClass D V (0, f ⊗ₜ[ℤ] generator m)) := by
    obtain ⟨U,h,hc,hxu,k,u,he⟩ := local_factor D V m hx c
    let fU := functionRestrict X h f
    refine ⟨U,h,hc,hxu,
      coefficientFormMultiply X U 1 (fU * u.inv) (holomorphicFunctionDerivative X U u.val),
      (fun i => k i • fU), ?_⟩
    rw [restrict_class (D := D) h (0, f ⊗ₜ[ℤ] generator m),
      ambientMap_apply D h 0 f (generator m), map_zero]
    change logDifferentialClass D U (0, functionRestrict X h f ⊗ₜ[ℤ] groupMap D h (generator m)) = _
    rw [generator, groupMap_of, he]
    exact presented_monomial c hc (functionRestrict X h f) k u
  let T := HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V
  let C : T →ₗ[ℂ] LogDifferentialRaw D V :=
    (logDifferentialClass D V).comp (LinearMap.inr ℂ (HolomorphicForm X V 1) T)
  have hT (t : T) : P (C t) := by
    induction t using TensorProduct.induction_on with
    | zero => exact hw 0
    | tmul f g =>
      obtain ⟨a,b,he⟩ := group_generator_difference g
      rw [he, TensorProduct.tmul_sub, map_sub, sub_eq_add_neg]
      exact hadd _ _ (hgen f a) (hneg _ (hgen f b))
    | add a b ha hb =>
      rw [map_add]
      exact hadd _ _ ha hb
  obtain ⟨⟨w,t⟩, rfl⟩ := (logDifferentialRelations D V).mkQ_surjective q
  change P (logDifferentialClass D V (w,t))
  have hs : logDifferentialClass D V (w,t) = logDifferentialClass D V (w,0) + C t := by
    change _ = _ + logDifferentialClass D V (0,t)
    simpa only [add_zero, zero_add] using class_add D V w 0 0 t
  rw [hs]
  exact hadd _ _ (hw w) (hT t)

end CodexAIGC.KahlerLocalPresentation

#print axioms CodexAIGC.KahlerLocalPresentation.local_presentation
end CodexAIGCKahlerLocalPresentationProof

section CodexAIGCKahlerRegularChartCoefficientsProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.HolomorphicCoordinateFunctions

namespace CodexAIGC.KahlerRegularChartCoefficients

variable {X : AnalyticManifold} {V : Opens X.space}
variable (e : Chart X) (hV : (V : Set X.space) ⊆ e.val.source)

def coefficient (w : HolomorphicForm X V 1) (i : Fin X.dimension) :
    HolomorphicFunction X V :=
  fromCoordinates e V hV (fun z => w.val e z (fun _ => Pi.single i 1))
    (fun z hz =>
      (AlternatingCoordinateAnalytic.evaluation (fun _ : Fin 1 =>
        (Pi.single i 1 : Coordinates X))).analyticAt _ |>.comp (w.property.2 e z hz))

theorem coefficient_at (w : HolomorphicForm X V 1) (i : Fin X.dimension) (y : V) :
    (coefficient e hV w i).val y = w.val e (e.val y.val) (fun _ => Pi.single i 1) :=
  fromCoordinates_at e V hV _ _ y

private theorem alt_eq_zero (w : Alt X 1)
    (hw : ∀ i : Fin X.dimension, w (fun _ => Pi.single i 1) = 0) : w = 0 := by
  let E := ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates X) ℂ (0 : Fin 1)
  let basis := Pi.basisFun ℂ (Fin X.dimension)
  apply E.symm.injective
  apply ContinuousLinearMap.ext
  intro v
  have h (i : Fin X.dimension) : E.symm w (basis i) = 0 := by
    change w (fun _ => basis i) = 0
    rw [Pi.basisFun_apply]
    exact hw i
  change E.symm w v = 0
  rw [← basis.sum_repr v]
  simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]

include hV in
theorem ordinary_injective (D : SimpleNormalCrossingDivisor X) :
    Function.Injective (ordinaryToLogSections D V 1) := by
  classical
  let P : Opens X.space := V ⊓ D.openComplement
  suffices h : ∀ w : HolomorphicForm X V 1, ordinaryToLogSections D V 1 w = 0 → w = 0 by
    intro a b he
    apply sub_eq_zero.mp
    apply h
    rw [map_sub, he, sub_self]
  intro w hw
  have hcoeff (i : Fin X.dimension) : coefficient e hV w i = 0 := by
    apply MeromorphicFractions.restrict_injective D V
    apply Subtype.ext
    funext y
    change (coefficient e hV w i).val ⟨y.val,y.property.1⟩ = (0 : ℂ)
    rw [coefficient_at]
    have hye : y.val ∈ e.val.source := hV y.property.1
    have hyz : e.val y.val ∈ chartDomain X P e := coordinate_mem e P y hye
    have hval := congrArg (fun f : LogarithmicForm D V 1 => f.val.val e (e.val y.val)) hw
    change (if e.val y.val ∈ chartDomain X P e then w.val e (e.val y.val) else 0) = 0 at hval
    rw [if_pos hyz] at hval
    exact congrArg (fun a : Alt X 1 => a (fun _ => Pi.single i 1)) hval
  have hAt (z : Coordinates X) (hz : z ∈ chartDomain X V e) : w.val e z = 0 := by
    apply alt_eq_zero
    intro i
    let y : V := ⟨e.val.symm z, interior_subset hz.2⟩
    have h := congrArg (fun f : HolomorphicFunction X V => f.val y) (hcoeff i)
    change (coefficient e hV w i).val y = (0 : ℂ) at h
    rw [coefficient_at, show e.val y.val = z from e.val.right_inv hz.1] at h
    exact h
  apply Subtype.ext
  funext f z
  by_cases hz : z ∈ chartDomain X V f
  · let y := f.val.symm z
    have hy : y ∈ V := interior_subset hz.2
    have hye := hV hy
    have he := hAt _ (coordinate_mem e V ⟨y,hy⟩ hye)
    have hn := HolomorphicLocalScalarProduct.scalar_eq_in_chart w (0 : HolomorphicForm X V 1)
      e f y hz.2 hz.2 hye (f.val.map_target hz.1) 1 (by rw [he]; simp)
    simpa only [y, f.val.right_inv hz.1, one_smul] using hn
  · exact w.property.1.1 f z hz

end CodexAIGC.KahlerRegularChartCoefficients

#print axioms CodexAIGC.KahlerRegularChartCoefficients.ordinary_injective
end CodexAIGCKahlerRegularChartCoefficientsProof

section CodexAIGCKahlerPresentedKernelProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace
open scoped TensorProduct
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KahlerPresentedKernel

open KahlerChartPresentation KahlerDivisorialMonomials KahlerCoordinateGenerators
  KahlerRegularChartCoefficients

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {V : Opens X.space}

private def ordinaryClass (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    HolomorphicForm X V 1 →ₗ[ℂ] LogDifferentialRaw D V :=
  (logDifferentialClass D V).comp (LinearMap.inl ℂ _ _)

private def tensorClass (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    (HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V) →ₗ[ℂ] LogDifferentialRaw D V :=
  (logDifferentialClass D V).comp (LinearMap.inr ℂ _ _)

private theorem compare_generator (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (w : HolomorphicForm X V 1) (f : HolomorphicFunction X V) (g : DivisorialGroupRaw D V) :
    logDifferentialComparison D V (logDifferentialClass D V (w, f ⊗ₜ[ℤ] g)) =
      ordinaryToLogSections D V 1 w + logCoefficientMultiply D V 1 f (dlogGroupRaw D V g) :=
  (Classical.choose_spec (exists_logDifferentialComparison D V)).1 w f g

private theorem compare_ordinary (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (w : HolomorphicForm X V 1) :
    logDifferentialComparison D V (ordinaryClass D V w) = ordinaryToLogSections D V 1 w := by
  have h := compare_generator D V w 0 0
  rw [TensorProduct.zero_tmul, map_zero] at h
  have hz : logCoefficientMultiply D V 1 0 0 = 0 := by
    apply Subtype.ext
    let U : Opens X.space := V ⊓ D.openComplement
    change coefficientFormMultiply X U 1 (functionRestrict X inf_le_left 0) 0 = 0
    exact (holomorphicFormModuleFunctions X U 1).smul_zero _
  rw [hz, add_zero] at h
  exact h

private theorem compare_branch (f : HolomorphicFunction X V) (m : divisorialSubmonoid D V) :
    logDifferentialComparison D V (tensorClass D V (f ⊗ₜ[ℤ] generator m)) =
      logCoefficientMultiply D V 1 f (dlogDivisorialValue D V m) := by
  have h := compare_generator D V 0 f (generator m)
  have hg : dlogGroupRaw D V (generator m) = dlogDivisorialValue D V m :=
    (Classical.choose_spec (exists_dlogGroupRaw D V)).1 m
  rw [hg, map_zero, zero_add] at h
  exact h

section Chart

variable {x : X.space} (c : AdaptedChart D.component x) (hV : (V : Set X.space) ⊆ c.chart.val.source)
variable (w : HolomorphicForm X V 1) (f : Fin c.branches → HolomorphicFunction X V)

private theorem presented_split :
    presented c hV w f = ordinaryClass D V w + tensorClass D V (terms c hV f) := by
  change logDifferentialClass D V (w, terms c hV f) =
    logDifferentialClass D V (w, 0) + logDifferentialClass D V (0, terms c hV f)
  simpa only [add_zero, zero_add] using class_add D V w 0 0 (terms c hV f)

theorem compare_presented :
    logDifferentialComparison D V (presented c hV w f) = ordinaryToLogSections D V 1 w +
      ∑ i, logCoefficientMultiply D V 1 (f i) (dlogDivisorialValue D V (branch V c hV i)) := by
  rw [presented_split, map_add, compare_ordinary]
  congr 1
  let B := (logDifferentialComparison D V).comp (tensorClass D V)
  change B (∑ i, f i ⊗ₜ[ℤ] generator (branch V c hV i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact compare_branch (f i) (branch V c hV i)

set_option maxHeartbeats 550000 in
private theorem coefficients_in_kernel
    (h : logDifferentialComparison D V (presented c hV w f) = 0) (i : Fin c.branches) :
    f i = -coefficient c.chart hV w (Fin.castLE c.branches_le i) * (branch V c hV i).val := by
  classical
  let U : Opens X.space := V ⊓ D.openComplement
  let hu : U ≤ V := inf_le_left
  let e := c.chart
  let j (i : Fin c.branches) := Fin.castLE c.branches_le i
  have hj : Function.Injective j := fun a b h => Fin.ext (congrArg (fun q : Fin X.dimension => q.val) h)
  apply MeromorphicFractions.restrict_injective D V
  apply Subtype.ext
  funext y
  let yV : V := ⟨y.val, y.property.1⟩
  let z := e.val y.val
  have hC := hV yV.property
  have hz : z ∈ chartDomain X U e := HolomorphicCoordinateFunctions.coordinate_mem e U y hC
  have hzV : z ∈ chartDomain X V e := ⟨hz.1,interior_mono hu hz.2⟩
  have hprod : localEquation c z ≠ 0 := MeromorphicFractions.equation_ne_zero D c hC y.property.2
  have hzn : z (j i) ≠ 0 := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  let v : Fin 1 → Coordinates X := fun _ => Pi.single (j i) 1
  have hRaw := congrArg (fun a : LogarithmicForm D V 1 => a.val.val e z v)
    ((compare_presented c hV w f).symm.trans h)
  simp only [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply] at hRaw
  change ((if z ∈ chartDomain X U e then w.val e z else 0) v) +
      ∑ l : Fin c.branches,
        (logCoefficientMultiply D V 1 (f l) (dlogDivisorialValue D V (branch V c hV l))).val.val e z v = 0
    at hRaw
  rw [if_pos hz] at hRaw
  have hval (l : Fin c.branches) :
      (logCoefficientMultiply D V 1 (f l) (dlogDivisorialValue D V (branch V c hV l))).val.val e z v =
        (f l).val yV * ((z (j l))⁻¹ * v 0 (j l)) := by
    change (coefficientFormMultiply X U 1 (functionRestrict X hu (f l))
      (dlogDivisorialValue D V (branch V c hV l)).val).val e z v = _
    have he := HolomorphicCoefficientCalculus.multiply_formula (X := X) (V := U) (p := 1)
      (functionRestrict X hu (f l)) (dlogDivisorialValue D V (branch V c hV l)).val e hz
    rw [he, HolomorphicCoefficientCalculus.value_restrict hu (f l) e hz,
      HolomorphicCoefficientCalculus.value, dif_pos hzV,
      dlog_branch V c hV l z hz]
    have hy : e.val.symm z = y.val := e.val.left_inv hC
    change (f l).val ⟨e.val.symm z, interior_subset hzV.2⟩ * ((z (j l))⁻¹ * v 0 (j l)) = _
    have harg : (⟨e.val.symm z, interior_subset hzV.2⟩ : V) = yV := Subtype.ext hy
    rw [harg]
  simp only [hval] at hRaw
  have hsum : (∑ l : Fin c.branches, (f l).val yV * ((z (j l))⁻¹ * v 0 (j l))) =
      (f i).val yV * (z (j i))⁻¹ := by
    rw [Finset.sum_eq_single i]
    · dsimp only [v]
      rw [Pi.single_eq_same, mul_one]
    · intro l _ hli
      have hne : j l ≠ j i := fun he => hli (hj he)
      simp [v, hne]
    · intro hn
      exact (hn (Finset.mem_univ i)).elim
  rw [hsum] at hRaw
  have he : (f i).val yV * (z (j i))⁻¹ = -(w.val e z v) := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm]
    exact hRaw
  change (f i).val yV =
    -(coefficient e hV w (j i)).val yV * (coordinate e V hV (j i)).val yV
  rw [coefficient_at, coordinate_at]
  calc
    (f i).val yV = ((f i).val yV * (z (j i))⁻¹) * z (j i) := by
      rw [mul_assoc, inv_mul_cancel₀ hzn, mul_one]
    _ = _ := by rw [he]

theorem eq_zero (h : logDifferentialComparison D V (presented c hV w f) = 0) :
    presented c hV w f = 0 := by
  let b (i : Fin c.branches) := -coefficient c.chart hV w (Fin.castLE c.branches_le i)
  let a (i : Fin c.branches) := coefficientFormMultiply X V 1 (b i)
    (holomorphicFunctionDerivative X V (branch V c hV i).val)
  have he (i : Fin c.branches) :
      tensorClass D V (f i ⊗ₜ[ℤ] generator (branch V c hV i)) = ordinaryClass D V (a i) := by
    rw [coefficients_in_kernel c hV w f h i]
    exact (KahlerDefiningRelation.relation (branch V c hV i) (b i)).symm
  have hs : presented c hV w f = ordinaryClass D V (w + ∑ i, a i) := by
    rw [presented_split, terms, map_sum, map_add, map_sum]
    simp only [he]
  have hzero : ordinaryToLogSections D V 1 (w + ∑ i, a i) = 0 := by
    rw [← compare_ordinary, ← hs]
    exact h
  have hw := ordinary_injective c.chart hV D (hzero.trans (map_zero _).symm)
  rw [hs, hw, map_zero]

end Chart
end CodexAIGC.KahlerPresentedKernel

#print axioms CodexAIGC.KahlerPresentedKernel.eq_zero
end CodexAIGCKahlerPresentedKernelProof

section CodexAIGCKahlerComparisonLocalIsoProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KahlerComparisonLocalIso

open KahlerLocalPresentation

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

theorem comparison_isIso (K : logDifferentialPresheaf D ⟶ logFormPresheaf D 1)
    (hK : ∀ V : Opens X.space, K.app (op V) = ModuleCat.ofHom (logDifferentialComparison D V)) :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map K) := by
  let J := Opens.grothendieckTopology X.space
  letI : Presheaf.IsLocallySurjective J K := ⟨by
    intro U s x hx
    let L := fun V : Opens X.space => logDifferentialComparison D V
    have hL := fun V w f g => (Classical.choose_spec (exists_logDifferentialComparison D V)).1 w f g
    obtain ⟨W, h, hxW, t, ht⟩ := KahlerLocalLifting.local_preimage D L hL U s x hx
    refine ⟨W, homOfLE h, ⟨t, ?_⟩, hxW⟩
    change K.app (op W) t = logFormRestrict D h 1 s
    rw [hK]
    exact ht⟩
  letI : Presheaf.IsLocallyInjective J K := ⟨by
    intro U a b hab x hx
    let c := Classical.choice (D.adapted x)
    let q : LogDifferentialRaw D U.unop := a - b
    obtain ⟨W, h, hc, hxW, w, f, he⟩ := local_presentation U.unop q hx c
    let r := homOfLE h
    have hUV : K.app U = ModuleCat.ofHom (logDifferentialComparison D U.unop) := hK _
    rw [hUV] at hab
    have hzero : logDifferentialComparison D U.unop q = 0 := by
      change logDifferentialComparison D U.unop (a - b) = _
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hn := ConcreteCategory.congr_hom (K.naturality r.op) q
    change K.app (op W) (restrict h q) = logFormRestrict D h 1 (K.app U q) at hn
    rw [hK, hUV] at hn
    change logDifferentialComparison D W (restrict h q) =
      logFormRestrict D h 1 (logDifferentialComparison D U.unop q) at hn
    rw [he, hzero, map_zero] at hn
    have hv : restrict h q = 0 := he.trans (KahlerPresentedKernel.eq_zero c hc w f hn)
    refine ⟨W, r, ?_, hxW⟩
    change restrict h a = restrict h b
    apply sub_eq_zero.mp
    exact (map_sub (restrict h) a b).symm.trans hv⟩
  exact (J.W_iff K).mp (J.W_of_isLocallyBijective K)

end CodexAIGC.KahlerComparisonLocalIso

#print axioms CodexAIGC.KahlerComparisonLocalIso.comparison_isIso
end CodexAIGCKahlerComparisonLocalIsoProof

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CategoryTheory TopologicalSpace

theorem logarithmicKahlerComparison_isIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : IsIso (logarithmicKahlerComparison D) := by 
  unfold logarithmicKahlerComparison
  apply CodexAIGC.KahlerComparisonLocalIso.comparison_isIso
  intro V
  rfl

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.logarithmicKahlerComparison_isIso
