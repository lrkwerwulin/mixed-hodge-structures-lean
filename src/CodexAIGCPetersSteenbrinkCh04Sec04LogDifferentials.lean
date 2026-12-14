import CodexAIGCSimplePoleCoefficient
import CodexAIGCPetersSteenbrinkCh04Sec04DivisorialLog
import CodexAIGCHolomorphicFunctionComposition
import CodexAIGCComplexAlternatingWedge
import CodexAIGCAlgebraTensorPair
import CodexAIGCHolomorphicScalarTower
import CodexAIGCHolomorphicRestrictionIdentities
import CodexAIGCQuotientTensorExt
import CodexAIGCDivisorialRestriction
import CodexAIGCNormalizedLinearFunctor
import CodexAIGCLogDifferentialPresheafConstruction

/-! Analytic logarithmic Kahler differentials as a quotient of ordinary
analytic one-forms plus O_X tensor_Z M^gp by d(alpha(m))=alpha(m)dlog(m).
The ordinary summand is the analytic cotangent module, not unrestricted
algebraic differentials of the abstract holomorphic function algebra. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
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
    by sorry⟩

theorem exists_dlogGroupRaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) :
    ∃! g : DivisorialGroupRaw D V →ₗ[ℤ] LogarithmicForm D V 1,
      ∀ m : divisorialSubmonoid D V,
        g (Additive.ofMul (Algebra.GrothendieckGroup.of m)) =
          dlogDivisorialValue D V m := by sorry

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
  ⟨holomorphicWedge X (V ⊓ D.openComplement) a.val b.val, by sorry⟩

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
            logCoefficientMultiply D V 1 f (dlogGroupRaw D V g) := by sorry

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

def logarithmicKahlerComparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    logarithmicKahlerSheaf D ⟶ logarithmicFormSheaf D 1 :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map {
    app := fun V => ModuleCat.ofHom (logDifferentialComparison D V.unop)
    naturality := by sorry }

theorem logarithmicKahlerComparison_isIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : IsIso (logarithmicKahlerComparison D) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
