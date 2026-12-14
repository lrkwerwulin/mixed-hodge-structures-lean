import CodexAIGCSymmetricPowerPrependInjective
import CodexAIGCNonemptyOpenSheafificationMono
import CodexAIGCSymmetricExteriorTransition
import CodexAIGCAntidiagonalTransition
import CodexAIGCSymmetricExteriorSquareZero
import CodexAIGCSymmetricExteriorNaturality
import CodexAIGCBoundedAntidiagonalTransport
import CodexAIGCPetersSteenbrinkCh04Sec04LogDifferentials
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import CodexAIGCSymmetricPowerMap
import CodexAIGCScalarTensorMap
import CodexAIGCExtendToFunctorMap

/-! Genuine rational Koszul terms, their differential on pure generators,
the transition maps, and the normalized comparison of Theorem 4.15.
Construction records specify terms/differentials, never a comparison theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

abbrev KoszulRawTerm {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) (V : Opens X.space) :=
  SymmetricPower ℚ (Fin a) (HolomorphicFunction X V) ⊗[ℚ]
    ↥(⋀[ℚ]^q (DivisorialGroupRationalRaw D V))

instance koszulRawTermAddCommGroup {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (a q : ℕ) (V : Opens X.space) :
    AddCommGroup (KoszulRawTerm D a q V) :=
  Module.addCommMonoidToAddCommGroup ℚ

def prependFunction {A : Type} {n : ℕ} (a : A) (f : Fin n → A) :
    Fin (n+1) → A :=
  fun i => if h : i.val=0 then a else f ⟨i.val-1,by omega⟩

def koszulPureTensor {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) (V : Opens X.space) (f : Fin a → HolomorphicFunction X V)
    (y : Fin q → DivisorialGroupRationalRaw D V) : KoszulRawTerm D a q V :=
  SymmetricPower.tprod ℚ f ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q y

def rationalGroupRestriction {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) {V W : Opens X.space} (h : W ≤ V) :
    DivisorialGroupRationalRaw D V →ₗ[ℚ] DivisorialGroupRationalRaw D W where
  toFun := TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
    (((groupCompletionPresheaf (divisorialMonoidSheaf D)).map (homOfLE h).op).hom)
  map_add' := by
    exact (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
      (((groupCompletionPresheaf (divisorialMonoidSheaf D)).map (homOfLE h).op).hom)).map_add
  map_smul' := by
    exact (TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (((groupCompletionPresheaf (divisorialMonoidSheaf D)).map (homOfLE h).op).hom)).map_smul

private theorem rationalGroupRestriction_id {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (z : DivisorialGroupRationalRaw D V) :
    rationalGroupRestriction D (V := V) (W := V) le_rfl z = z := by
  change CodexAIGC.ScalarTensorMap.map (R := ℤ) (S := ℚ)
    (((groupCompletionPresheaf (divisorialMonoidSheaf D)).map (𝟙 (op V))).hom) z = z
  exact CodexAIGC.ScalarTensorMap.functor_id
    (groupCompletionPresheaf (divisorialMonoidSheaf D)) (op V) z

private theorem rationalGroupRestriction_comp {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) {U V W : Opens X.space}
    (h : V ≤ U) (k : W ≤ V) (z : DivisorialGroupRationalRaw D U) :
    rationalGroupRestriction D (V := V) (W := W) k
      (rationalGroupRestriction D (V := U) (W := V) h z) =
      rationalGroupRestriction D (V := U) (W := W) (le_trans k h) z := by
  change CodexAIGC.ScalarTensorMap.map (R := ℤ) (S := ℚ)
      (((groupCompletionPresheaf (divisorialMonoidSheaf D)).map (homOfLE k).op).hom)
      (CodexAIGC.ScalarTensorMap.map (R := ℤ) (S := ℚ)
        (((groupCompletionPresheaf (divisorialMonoidSheaf D)).map (homOfLE h).op).hom) z) =
    CodexAIGC.ScalarTensorMap.map (R := ℤ) (S := ℚ)
      (((groupCompletionPresheaf (divisorialMonoidSheaf D)).map
        ((homOfLE h).op ≫ (homOfLE k).op)).hom) z
  rw [Functor.map_comp]
  exact CodexAIGC.ScalarTensorMap.map_comp _ _ z

/-- Unique map between the actual symmetric/exterior tensor quotients,
determined on all their pure generators. -/
theorem exists_koszulRawRestriction {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (a q : ℕ) {V W : Opens X.space} (h : W ≤ V) :
    ∃! L : KoszulRawTerm D a q V →ₗ[ℚ] KoszulRawTerm D a q W,
      ∀ f y, L (koszulPureTensor D a q V f y) =
        koszulPureTensor D a q W
          (fun i => functionRestrict X h (f i))
          (fun i => rationalGroupRestriction D h (y i)) := by
  let u : HolomorphicFunction X V →ₗ[ℚ] HolomorphicFunction X W :=
    (functionRestrict X h).toLinearMap.restrictScalars ℚ
  let L : KoszulRawTerm D a q V →ₗ[ℚ] KoszulRawTerm D a q W :=
    TensorProduct.map (CodexAIGC.SymmetricPowerMap.map (ι := Fin a) u)
      (exteriorPower.map q (rationalGroupRestriction D h))
  have hL : ∀ f y, L (koszulPureTensor D a q V f y) =
      koszulPureTensor D a q W
        (fun i => functionRestrict X h (f i))
        (fun i => rationalGroupRestriction D h (y i)) := by
    intro f y
    simp only [L, koszulPureTensor, TensorProduct.map_tmul,
      CodexAIGC.SymmetricPowerMap.map_tprod, exteriorPower.map_apply_ιMulti]
    rfl
  refine ⟨L, hL, ?_⟩
  intro G hG
  apply CodexAIGC.SymmetricPowerMap.tensor_ext
  intro f y
  exact (hG f y).trans (hL f y).symm

def koszulTermPresheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    TopCat.Presheaf (ModuleCat ℚ) X.space where
  obj V := ModuleCat.of ℚ (KoszulRawTerm D a q V.unop)
  map u := ModuleCat.ofHom (Classical.choose (exists_koszulRawRestriction D a q
    (leOfHom u.unop)))
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    apply CodexAIGC.SymmetricPowerMap.tensor_ext
    intro f y
    change (Classical.choose (exists_koszulRawRestriction D a q (show V.unop ≤ V.unop from le_rfl)))
      (koszulPureTensor D a q V.unop f y) = koszulPureTensor D a q V.unop f y
    rw [(Classical.choose_spec (exists_koszulRawRestriction D a q (show V.unop ≤ V.unop from le_rfl))).1]
    have hf : (fun i => functionRestrict X le_rfl (f i)) = f := by
      funext i
      apply Subtype.ext
      rfl
    rw [hf]
    congr 1
    funext i
    exact rationalGroupRestriction_id D V.unop (y i)
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply CodexAIGC.SymmetricPowerMap.tensor_ext
    intro v y
    let h : V.unop ≤ U.unop := leOfHom f.unop
    let k : W.unop ≤ V.unop := leOfHom g.unop
    let vh : Fin a → HolomorphicFunction X V.unop :=
      fun i => functionRestrict X h (v i)
    let yh : Fin q → DivisorialGroupRationalRaw D V.unop :=
      fun i => rationalGroupRestriction D h (y i)
    have H0 := (Classical.choose_spec (exists_koszulRawRestriction D a q h)).1 v y
    have H1 := (Classical.choose_spec (exists_koszulRawRestriction D a q k)).1 vh yh
    have H2 := (Classical.choose_spec
      (exists_koszulRawRestriction D a q (show W.unop ≤ U.unop from le_trans k h))).1 v y
    have hf : (fun i : Fin a => functionRestrict X (V := V.unop) (W := W.unop) k (vh i)) =
        (fun i : Fin a => functionRestrict X (V := U.unop) (W := W.unop) (le_trans k h) (v i)) := by
      funext i
      apply Subtype.ext
      rfl
    have hy : (fun i : Fin q => rationalGroupRestriction D (V := V.unop) (W := W.unop) k (yh i)) =
        (fun i : Fin q => rationalGroupRestriction D (V := U.unop) (W := W.unop) (le_trans k h) (y i)) := by
      funext i
      exact rationalGroupRestriction_comp D h k (y i)
    have Hformula := congrArg₂ (koszulPureTensor D a q W.unop) hf hy
    have HG := (congrArg (fun z : KoszulRawTerm D a q V.unop =>
      (Classical.choose (exists_koszulRawRestriction D a q k)) z) H0).trans H1
    exact H2.trans (Hformula.symm.trans HG.symm)

def koszulTermSheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (a q : ℕ) : ModuleSheaf ℚ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).obj
    (koszulTermPresheaf D a q)

def koszulTermUnit {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    koszulTermPresheaf D a q ⟶ (koszulTermSheaf D a q).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).unit.app _

structure KoszulTerms {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p : ℕ) where
  complex : CochainComplex (ModuleSheaf ℚ X.space) ℕ
  termIso : ∀ (q : ℕ) (_hq : q ≤ p), complex.X q ≅ koszulTermSheaf D (p-q) q
  above : ∀ q, p < q → CategoryTheory.Limits.IsZero (complex.X q)

def KoszulTerms.pure {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {p : ℕ} (K : KoszulTerms D p) (q : ℕ) (hq : q ≤ p) (V : Opens X.space)
    (f : Fin (p-q) → HolomorphicFunction X V)
    (y : Fin q → DivisorialGroupRationalRaw D V) :
    (K.complex.X q).obj.obj (op V) :=
  ((K.termIso q hq).inv.hom.app (op V)).hom
    (((koszulTermUnit D (p-q) q).app (op V)).hom
      (koszulPureTensor D (p-q) q V f y))

def omitFactor {A : Type} {n : ℕ} (hn : 0 < n) (f : Fin n → A) (i : Fin n) :
    Fin (n-1) → A :=
  fun j => f (Fin.cast (by omega : (n-1)+1=n)
    ((Fin.cast (by omega : n=(n-1)+1) i).succAbove j))

structure KoszulComplexModel {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) extends KoszulTerms D p where
  differential_formula : ∀ (q : ℕ) (hq : q < p) (V : Opens X.space)
    (f : Fin (p-q) → HolomorphicFunction X V)
    (y : Fin q → DivisorialGroupRationalRaw D V),
    ((complex.d q (q+1)).hom.app (op V)).hom
      (toKoszulTerms.pure q (by omega) V f y) =
      ∑ i : Fin (p-q),
        toKoszulTerms.pure (q+1) (by omega) V
          (fun j => omitFactor (n := p-q) (by omega) f i
            (Fin.cast (by omega : p-(q+1)=(p-q)-1) j))
          (prependFunction (exponentialRationalRaw D V (f i)) y)

section CodexKoszulConstructionCompletion
open scoped BigOperators ZeroObject
namespace CodexKoszulRaw66

private theorem exponential_restriction {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {V W : Opens X.space} (h : W ≤ V) (f : HolomorphicFunction X V) :
    rationalGroupRestriction D h (exponentialRationalRaw D V f) =
      exponentialRationalRaw D W (functionRestrict X h f) := by
  have hn := (exponentialPresheaf D).naturality ((homOfLE h).op)
  have he := congrArg (fun m => m.hom f) hn
  change exponentialRaw D W (functionRestrict X h f) =
    (((groupCompletionPresheaf (divisorialMonoidSheaf D)).map ((homOfLE h).op)).hom)
      (exponentialRaw D V f) at he
  change TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
    (((groupCompletionPresheaf (divisorialMonoidSheaf D)).map ((homOfLE h).op)).hom)
      ((1 : ℚ) ⊗ₜ[ℤ] exponentialRaw D V f) =
    (1 : ℚ) ⊗ₜ[ℤ] exponentialRaw D W (functionRestrict X h f)
  rw [TensorProduct.map_tmul,LinearMap.id_apply,← he]

private def restrictionMap {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) {V W : Opens X.space} (h : W ≤ V) :
    KoszulRawTerm D a q V →ₗ[ℚ] KoszulRawTerm D a q W :=
  let u : HolomorphicFunction X V →ₗ[ℚ] HolomorphicFunction X W :=
    (functionRestrict X h).toLinearMap.restrictScalars ℚ
  TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) u)
    (exteriorPower.map q (rationalGroupRestriction D h))

private theorem restriction_eq {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) {V W : Opens X.space} (h : W ≤ V) :
    Classical.choose (exists_koszulRawRestriction D a q h) =
      restrictionMap D a q h := by
  symm
  apply (Classical.choose_spec (exists_koszulRawRestriction D a q h)).2
  intro f y
  simp only [restrictionMap,koszulPureTensor,TensorProduct.map_tmul,SymmetricPowerMap.map_tprod,
    exteriorPower.map_apply_ιMulti]
  rfl

private def raw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) (V : Opens X.space) : KoszulRawTerm D (a+1) q V →ₗ[ℚ] KoszulRawTerm D a (q+1) V :=
  SymmetricExteriorDifferential.d (exponentialRationalRaw D V) a q

private theorem raw_naturality {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) {V W : Opens X.space} (h : W ≤ V) :
    (raw D a q W).comp (Classical.choose (exists_koszulRawRestriction D (a+1) q h)) =
      (Classical.choose (exists_koszulRawRestriction D a (q+1) h)).comp (raw D a q V) := by
  let F : HolomorphicFunction X V →ₗ[ℚ] HolomorphicFunction X W :=
    (functionRestrict X h).toLinearMap.restrictScalars ℚ
  have he : (rationalGroupRestriction D h).comp (exponentialRationalRaw D V) =
      (exponentialRationalRaw D W).comp F := by
    apply LinearMap.ext
    intro f
    exact exponential_restriction D h f
  calc
    _ = (raw D a q W).comp (restrictionMap D (a+1) q h) :=
      congrArg (fun L => (raw D a q W).comp L) (restriction_eq D (a+1) q h)
    _ = (restrictionMap D a (q+1) h).comp (raw D a q V) :=
      (SymmetricExteriorDifferential.d_naturality (exponentialRationalRaw D V)
        (exponentialRationalRaw D W) F (rationalGroupRestriction D h) he a q).symm
    _ = _ := congrArg (fun L => L.comp (raw D a q V)) (restriction_eq D a (q+1) h).symm

private def presheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    koszulTermPresheaf D (a+1) q ⟶ koszulTermPresheaf D a (q+1) where
  app V := ModuleCat.ofHom (raw D a q V.unop)
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    exact raw_naturality D a q (leOfHom f.unop)

private theorem presheaf_sq {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    presheaf D (a+1) q ≫ presheaf D a (q+1) = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  exact SymmetricExteriorDifferential.d_comp_d (exponentialRationalRaw D V.unop) a q

private def sheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    koszulTermSheaf D (a+1) q ⟶ koszulTermSheaf D a (q+1) :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).map (presheaf D a q)

private theorem sheaf_sq {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    sheaf D (a+1) q ≫ sheaf D a (q+1) = 0 := by
  unfold sheaf
  rw [← Functor.map_comp,presheaf_sq,Functor.map_zero]

end CodexKoszulRaw66
namespace CodexKoszulModel66

private theorem prepend_eq {A : Type} {n : ℕ} (a : A) (f : Fin n → A) :
    prependFunction a f = Fin.cons a f := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [prependFunction]

private theorem sheaf_pure {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) (V : Opens X.space) (f : Fin (a+1) → HolomorphicFunction X V)
    (y : Fin q → DivisorialGroupRationalRaw D V) :
    ((CodexKoszulRaw66.sheaf D a q).hom.app (op V)).hom
      (((koszulTermUnit D (a+1) q).app (op V)).hom (koszulPureTensor D (a+1) q V f y)) =
    ∑ i : Fin (a+1),((koszulTermUnit D a (q+1)).app (op V)).hom
      (koszulPureTensor D a (q+1) V (fun j => f (i.succAbove j))
        (Fin.cons (exponentialRationalRaw D V (f i)) y)) := by
  have hn := (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℚ)).unit.naturality (CodexKoszulRaw66.presheaf D a q)
  have he := congrArg (fun t => (t.app (op V)).hom (koszulPureTensor D (a+1) q V f y)) hn
  change ((koszulTermUnit D a (q+1)).app (op V)).hom
      (CodexKoszulRaw66.raw D a q V (koszulPureTensor D (a+1) q V f y)) =
    ((CodexKoszulRaw66.sheaf D a q).hom.app (op V)).hom
      (((koszulTermUnit D (a+1) q).app (op V)).hom (koszulPureTensor D (a+1) q V f y)) at he
  rw [← he]
  simp only [CodexKoszulRaw66.raw,koszulPureTensor,
    SymmetricExteriorDifferential.d_pure,map_sum]

private def terms {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) : KoszulTerms D p where
  complex := BoundedAntidiagonalComplex.complex (koszulTermSheaf D)
    (CodexKoszulRaw66.sheaf D) (CodexKoszulRaw66.sheaf_sq D) p
  termIso := BoundedAntidiagonalComplex.termIso (koszulTermSheaf D)
    (CodexKoszulRaw66.sheaf D) (CodexKoszulRaw66.sheaf_sq D) p
  above := BoundedAntidiagonalComplex.above (koszulTermSheaf D)
    (CodexKoszulRaw66.sheaf D) (CodexKoszulRaw66.sheaf_sq D) p

private theorem sheaf_cast_pure {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q n : ℕ) (h : n=a+1) (V : Opens X.space)
    (f : Fin n → HolomorphicFunction X V) (y : Fin q → DivisorialGroupRationalRaw D V) :
    ((CodexKoszulRaw66.sheaf D a q).hom.app (op V)).hom
      (((eqToHom (congrArg (fun k => koszulTermSheaf D k q) h)).hom.app (op V)).hom
        (((koszulTermUnit D n q).app (op V)).hom (koszulPureTensor D n q V f y))) =
    ∑ i : Fin n,((koszulTermUnit D a (q+1)).app (op V)).hom
      (koszulPureTensor D a (q+1) V
        (fun j => omitFactor (n := n) (by omega) f i (Fin.cast (by omega : a=n-1) j))
        (prependFunction (exponentialRationalRaw D V (f i)) y)) := by
  subst n
  simpa only [eqToHom_refl,ObjectProperty.FullSubcategory.id_hom,NatTrans.id_app,
    ModuleCat.hom_id,LinearMap.id_apply,omitFactor,Nat.add_sub_cancel,Fin.cast_eq_self,prepend_eq]
    using sheaf_pure D a q V f y

private theorem model_exists {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    Nonempty (KoszulComplexModel D p) := by
  refine ⟨{ toKoszulTerms := terms D p, differential_formula := ?_ }⟩
  intro q hq V f y
  have hd := BoundedAntidiagonalComplex.inv_d (koszulTermSheaf D)
    (CodexKoszulRaw66.sheaf D) (CodexKoszulRaw66.sheaf_sq D) p q hq
  have hv := congrArg (fun t => (t.hom.app (op V)).hom
    (((koszulTermUnit D (p-q) q).app (op V)).hom (koszulPureTensor D (p-q) q V f y))) hd
  have hp := sheaf_cast_pure D (p-(q+1)) q (p-q) (by omega) V f y
  have ht := congrArg (fun z => (((terms D p).termIso (q+1) (by omega)).inv.hom.app (op V)).hom z) hp
  simp only [map_sum] at ht
  dsimp only [KoszulTerms.pure]
  exact hv.trans (by simpa only [terms,ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app,ModuleCat.hom_comp,LinearMap.comp_apply] using ht)

end CodexKoszulModel66

end CodexKoszulConstructionCompletion

theorem exists_koszulComplexModel {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    Nonempty (KoszulComplexModel D p) := by exact CodexKoszulModel66.model_exists D p

def koszulModel {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :=
  Classical.choice (exists_koszulComplexModel D p)

def koszulComplex {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    NativeSheafFilteredComplexData.Complex ℚ X.space :=
  extendNat (koszulModel D p).complex

theorem koszulComplex_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ∃ n : ℤ, (koszulComplex D p).IsStrictlyGE n := by
  exact ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
    ((koszulModel D p).complex.extend ComplexShape.embeddingUpNat) 0)⟩

def koszulPlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    CochainComplex.Plus (ModuleSheaf ℚ X.space) :=
  ⟨koszulComplex D p,koszulComplex_bounded D p⟩

section CodexKoszulTransitionCompletion
open scoped TensorProduct BigOperators
namespace CodexKoszulUnit67

private theorem exponential_section_one {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) : exponentialDivisorialSection D V 1 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change Complex.exp (MixedHodge.TateComplexLattice.periodBase * (1 : ℂ)) = 1
  simpa only [mul_one,MixedHodge.TateComplexLattice.periodBase,Complex.ofReal_mul,
    Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I

private theorem exponential_one {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) : exponentialRaw D V 1 = 0 := by
  change Additive.ofMul (Algebra.GrothendieckGroup.of (exponentialDivisorialSection D V 1)) = 0
  rw [exponential_section_one,map_one]
  rfl

private theorem rational_one {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) : exponentialRationalRaw D V 1 = 0 := by
  change (1 : ℚ) ⊗ₜ[ℤ] exponentialRaw D V 1 = 0
  rw [exponential_one,TensorProduct.tmul_zero]

end CodexKoszulUnit67
namespace CodexKoszulExt67

private theorem sheaf_hom_ext {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) {Y : ModuleSheaf ℚ X.space} {φ ψ : koszulTermSheaf D a q ⟶ Y}
    (h : ∀ (V : Opens X.space) f y,
      (φ.hom.app (op V)).hom (((koszulTermUnit D a q).app (op V)).hom (koszulPureTensor D a q V f y)) =
      (ψ.hom.app (op V)).hom (((koszulTermUnit D a q).app (op V)).hom (koszulPureTensor D a q V f y))) :
    φ = ψ := by
  apply ((sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).homEquiv
    (koszulTermPresheaf D a q) Y).injective
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext (R := ℚ) (ι := Fin a) (M := HolomorphicFunction X V.unop)
    (V := DivisorialGroupRationalRaw D V.unop)
  intro f y
  exact h V.unop f y

private theorem model_hom_ext {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {p : ℕ} (K : KoszulTerms D p) (q : ℕ) (hq : q ≤ p)
    {Y : ModuleSheaf ℚ X.space} {φ ψ : K.complex.X q ⟶ Y}
    (h : ∀ (V : Opens X.space) f y,
      (φ.hom.app (op V)).hom (K.pure q hq V f y) =
      (ψ.hom.app (op V)).hom (K.pure q hq V f y)) : φ = ψ := by
  apply (cancel_epi (K.termIso q hq).inv).mp
  apply sheaf_hom_ext D (p-q) q
  intro V f y
  exact h V f y

private theorem complex_hom_ext {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {p : ℕ} (K : KoszulTerms D p) {L : CochainComplex (ModuleSheaf ℚ X.space) ℕ}
    {φ ψ : K.complex ⟶ L}
    (h : ∀ q (hq : q ≤ p) (V : Opens X.space) f y,
      ((φ.f q).hom.app (op V)).hom (K.pure q hq V f y) =
      ((ψ.f q).hom.app (op V)).hom (K.pure q hq V f y)) : φ = ψ := by
  apply HomologicalComplex.Hom.ext
  funext q
  by_cases hq : q ≤ p
  · exact model_hom_ext K q hq (h q hq)
  · exact (K.above q (by omega)).eq_of_src _ _

end CodexKoszulExt67
namespace CodexKoszulDiagram67

private theorem inv_d {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {p : ℕ} (K : KoszulComplexModel D p) (q : ℕ) (hq : q < p) :
    (K.termIso q (by omega)).inv ≫ K.complex.d q (q+1) =
      eqToHom (congrArg (fun n => koszulTermSheaf D n q) (by omega : p-q=p-(q+1)+1)) ≫
        CodexKoszulRaw66.sheaf D (p-(q+1)) q ≫ (K.termIso (q+1) (by omega)).inv := by
  apply CodexKoszulExt67.sheaf_hom_ext D (p-q) q
  intro V f y
  have hk := K.differential_formula q hq V f y
  have hp := CodexKoszulModel66.sheaf_cast_pure D (p-(q+1)) q (p-q) (by omega) V f y
  have ht := congrArg (fun z => ((K.termIso (q+1) (by omega)).inv.hom.app (op V)).hom z) hp
  simp only [map_sum] at ht
  simpa only [KoszulTerms.pure,ObjectProperty.FullSubcategory.comp_hom,NatTrans.comp_app,
    ModuleCat.hom_comp,LinearMap.comp_apply] using hk.trans ht.symm

end CodexKoszulDiagram67
namespace CodexKoszulTransitionRaw67

private def raw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) (V : Opens X.space) :
    KoszulRawTerm D a q V →ₗ[ℚ] KoszulRawTerm D (a+1) q V :=
  TensorProduct.map (SymmetricPowerPrepend.map a (1 : HolomorphicFunction X V)) LinearMap.id

private theorem raw_pure {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) (V : Opens X.space) (f : Fin a → HolomorphicFunction X V)
    (y : Fin q → DivisorialGroupRationalRaw D V) :
    raw D a q V (koszulPureTensor D a q V f y) =
      koszulPureTensor D (a+1) q V (Fin.cons 1 f) y := by
  simp only [raw,koszulPureTensor,TensorProduct.map_tmul,SymmetricPowerPrepend.map_tprod,
    LinearMap.id_apply]

private theorem raw_explicit_naturality {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) {V W : Opens X.space} (h : W ≤ V) :
    (raw D a q W).comp (CodexKoszulRaw66.restrictionMap D a q h) =
      (CodexKoszulRaw66.restrictionMap D (a+1) q h).comp (raw D a q V) := by
  let F : HolomorphicFunction X V →ₗ[ℚ] HolomorphicFunction X W :=
    (functionRestrict X h).toLinearMap.restrictScalars ℚ
  have hf : F 1=1 := map_one (functionRestrict X h)
  exact SymmetricExteriorTransition.tensor_naturality (R := ℚ)
    (M := HolomorphicFunction X V) (M' := HolomorphicFunction X W)
    (N := DivisorialGroupRationalRaw D V) (N' := DivisorialGroupRationalRaw D W)
    F (rationalGroupRestriction D h) (1 : HolomorphicFunction X V) (1 : HolomorphicFunction X W) hf a q

private theorem raw_naturality {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) {V W : Opens X.space} (h : W ≤ V) :
    (raw D a q W).comp (Classical.choose (exists_koszulRawRestriction D a q h)) =
      (Classical.choose (exists_koszulRawRestriction D (a+1) q h)).comp (raw D a q V) := by
  calc
    _ = (raw D a q W).comp (CodexKoszulRaw66.restrictionMap D a q h) :=
      congrArg (fun L => (raw D a q W).comp L) (CodexKoszulRaw66.restriction_eq D a q h)
    _ = (CodexKoszulRaw66.restrictionMap D (a+1) q h).comp (raw D a q V) :=
      raw_explicit_naturality D a q h
    _ = _ := congrArg (fun L => L.comp (raw D a q V))
      (CodexKoszulRaw66.restriction_eq D (a+1) q h).symm

private def presheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    koszulTermPresheaf D a q ⟶ koszulTermPresheaf D (a+1) q where
  app V := ModuleCat.ofHom (raw D a q V.unop)
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    exact raw_naturality D a q (leOfHom f.unop)

private theorem presheaf_comm {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    presheaf D (a+1) q ≫ CodexKoszulRaw66.presheaf D (a+1) q =
      CodexKoszulRaw66.presheaf D a q ≫ presheaf D a (q+1) := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  exact SymmetricExteriorTransition.comm (exponentialRationalRaw D V.unop) 1
    (CodexKoszulUnit67.rational_one D V.unop) a q

private theorem presheaf_boundary {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (q : ℕ) :
    presheaf D 0 q ≫ CodexKoszulRaw66.presheaf D 0 q = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  exact SymmetricExteriorTransition.boundary (exponentialRationalRaw D V.unop) 1
    (CodexKoszulUnit67.rational_one D V.unop) q

private def sheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    koszulTermSheaf D a q ⟶ koszulTermSheaf D (a+1) q :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).map (presheaf D a q)

private theorem sheaf_comm {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    sheaf D (a+1) q ≫ CodexKoszulRaw66.sheaf D (a+1) q =
      CodexKoszulRaw66.sheaf D a q ≫ sheaf D a (q+1) := by
  unfold sheaf CodexKoszulRaw66.sheaf
  rw [← Functor.map_comp,← Functor.map_comp,presheaf_comm]

private theorem sheaf_boundary {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (q : ℕ) :
    sheaf D 0 q ≫ CodexKoszulRaw66.sheaf D 0 q = 0 := by
  unfold sheaf CodexKoszulRaw66.sheaf
  rw [← Functor.map_comp,presheaf_boundary,Functor.map_zero]

private theorem sheaf_pure {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) (V : Opens X.space) (f : Fin a → HolomorphicFunction X V)
    (y : Fin q → DivisorialGroupRationalRaw D V) :
    ((sheaf D a q).hom.app (op V)).hom
      (((koszulTermUnit D a q).app (op V)).hom (koszulPureTensor D a q V f y)) =
    ((koszulTermUnit D (a+1) q).app (op V)).hom (koszulPureTensor D (a+1) q V (Fin.cons 1 f) y) := by
  have hn := (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℚ)).unit.naturality (presheaf D a q)
  have he := congrArg (fun t => (t.app (op V)).hom (koszulPureTensor D a q V f y)) hn
  change ((koszulTermUnit D (a+1) q).app (op V)).hom
      (raw D a q V (koszulPureTensor D a q V f y)) =
    ((sheaf D a q).hom.app (op V)).hom
      (((koszulTermUnit D a q).app (op V)).hom (koszulPureTensor D a q V f y)) at he
  rw [← he,raw_pure]

private theorem sheaf_cast_pure {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (n m q : ℕ) (h : n+1=m) (V : Opens X.space)
    (f : Fin n → HolomorphicFunction X V) (y : Fin q → DivisorialGroupRationalRaw D V) :
    ((eqToHom (congrArg (fun a => koszulTermSheaf D a q) h)).hom.app (op V)).hom
      (((sheaf D n q).hom.app (op V)).hom
        (((koszulTermUnit D n q).app (op V)).hom (koszulPureTensor D n q V f y))) =
    ((koszulTermUnit D m q).app (op V)).hom (koszulPureTensor D m q V
      (fun j => prependFunction (1 : HolomorphicFunction X V) f (Fin.cast h.symm j)) y) := by
  subst m
  simpa only [eqToHom_refl,ObjectProperty.FullSubcategory.id_hom,NatTrans.id_app,
    ModuleCat.hom_id,LinearMap.id_apply,Fin.cast_eq_self,CodexKoszulModel66.prepend_eq]
    using sheaf_pure D n q V f y

end CodexKoszulTransitionRaw67
namespace CodexKoszulTransitionModel67

private def map {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {p : ℕ}
    (K : KoszulComplexModel D p) (L : KoszulComplexModel D (p+1)) : K.complex ⟶ L.complex :=
  AntidiagonalTransition.map (koszulTermSheaf D) (CodexKoszulRaw66.sheaf D)
    (CodexKoszulTransitionRaw67.sheaf D) p K.complex L.complex K.termIso L.termIso
    (CodexKoszulDiagram67.inv_d K) (CodexKoszulDiagram67.inv_d L)
    (CodexKoszulTransitionRaw67.sheaf_comm D) (CodexKoszulTransitionRaw67.sheaf_boundary D)

private theorem map_pure {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {p : ℕ}
    (K : KoszulComplexModel D p) (L : KoszulComplexModel D (p+1)) (q : ℕ) (hq : q ≤ p)
    (V : Opens X.space) (f : Fin (p-q) → HolomorphicFunction X V)
    (y : Fin q → DivisorialGroupRationalRaw D V) :
    (((map K L).f q).hom.app (op V)).hom (K.toKoszulTerms.pure q hq V f y) =
      L.toKoszulTerms.pure q (by omega) V
        (fun j => prependFunction (1 : HolomorphicFunction X V) f (Fin.cast (by omega : (p+1)-q=(p-q)+1) j)) y := by
  have hd := AntidiagonalTransition.component_formula (koszulTermSheaf D)
    (CodexKoszulTransitionRaw67.sheaf D) p K.complex L.complex K.termIso L.termIso q hq
  have hv := congrArg (fun t => (t.hom.app (op V)).hom
    (((koszulTermUnit D (p-q) q).app (op V)).hom (koszulPureTensor D (p-q) q V f y))) hd
  have hp := CodexKoszulTransitionRaw67.sheaf_cast_pure D (p-q) ((p+1)-q) q (by omega) V f y
  have ht := congrArg (fun z => ((L.termIso q (by omega)).inv.hom.app (op V)).hom z) hp
  dsimp only [KoszulTerms.pure]
  exact hv.trans (by simpa only [ObjectProperty.FullSubcategory.comp_hom,NatTrans.comp_app,
    ModuleCat.hom_comp,LinearMap.comp_apply] using ht)

private theorem exists_transition {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ∃! u : (koszulModel D p).complex ⟶ (koszulModel D (p+1)).complex,
      ∀ (q : ℕ) (hq : q ≤ p) (V : Opens X.space)
        (f : Fin (p-q) → HolomorphicFunction X V) (y : Fin q → DivisorialGroupRationalRaw D V),
        ((u.f q).hom.app (op V)).hom ((koszulModel D p).toKoszulTerms.pure q hq V f y) =
          (koszulModel D (p+1)).toKoszulTerms.pure q (by omega) V
            (fun j => prependFunction (1 : HolomorphicFunction X V) f
              (Fin.cast (by omega : (p+1)-q=(p-q)+1) j)) y := by
  refine ⟨map (koszulModel D p) (koszulModel D (p+1)),map_pure _ _,?_⟩
  intro u hu
  apply CodexKoszulExt67.complex_hom_ext (koszulModel D p).toKoszulTerms
  intro q hq V f y
  exact (hu q hq V f y).trans (map_pure (koszulModel D p) (koszulModel D (p+1)) q hq V f y).symm

end CodexKoszulTransitionModel67

end CodexKoszulTransitionCompletion

theorem exists_koszulTransitionNat {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ∃! u : (koszulModel D p).complex ⟶ (koszulModel D (p+1)).complex,
      ∀ (q : ℕ) (hq : q ≤ p) (V : Opens X.space)
        (f : Fin (p-q) → HolomorphicFunction X V)
        (y : Fin q → DivisorialGroupRationalRaw D V),
        ((u.f q).hom.app (op V)).hom
          ((koszulModel D p).toKoszulTerms.pure q hq V f y) =
        (koszulModel D (p+1)).toKoszulTerms.pure q (by omega) V
          (fun j => prependFunction (1 : HolomorphicFunction X V) f (Fin.cast (by omega : (p+1)-q=(p-q)+1) j)) y := by exact CodexKoszulTransitionModel67.exists_transition D p

def koszulTransition {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    koszulComplex D p ⟶ koszulComplex D (p+1) :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf ℚ X.space)).map
    (Classical.choose (exists_koszulTransitionNat D p))

namespace CodexKoszulMono68

private theorem one_ne_zero {X : AnalyticManifold} (V : Opens X.space) (hV : (V : Set X.space).Nonempty) :
    (1 : HolomorphicFunction X V) ≠ 0 := by
  obtain ⟨x,hx⟩ := hV
  intro h
  have he := congrArg (fun f : HolomorphicFunction X V => f.val ⟨x,hx⟩) h
  exact _root_.one_ne_zero (show (1 : ℂ)=0 from he)

private theorem raw_injective {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) (V : Opens X.space) (hV : (V : Set X.space).Nonempty) :
    Function.Injective (CodexKoszulTransitionRaw67.raw D a q V) := by
  exact SymmetricPowerPrependInjective.tensor_of_ne_zero a 1 (one_ne_zero V hV)

private theorem sheaf_mono {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    Mono (CodexKoszulTransitionRaw67.sheaf D a q) := by
  exact NonemptyOpenSheafificationMono.mono (CodexKoszulTransitionRaw67.presheaf D a q)
    (fun V hV => raw_injective D a q V hV)

private theorem model_component_mono {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {p : ℕ}
    (K : KoszulComplexModel D p) (L : KoszulComplexModel D (p+1)) (q : ℕ) :
    Mono ((CodexKoszulTransitionModel67.map K L).f q) := by
  by_cases hq : q ≤ p
  · change Mono (AntidiagonalTransition.component (koszulTermSheaf D)
      (CodexKoszulTransitionRaw67.sheaf D) p K.complex L.complex K.termIso L.termIso q)
    simp only [AntidiagonalTransition.component,dif_pos hq]
    letI := sheaf_mono D (p-q) q
    infer_instance
  · exact ⟨fun a b _ => (K.above q (by omega)).eq_of_tgt a b⟩

private theorem chosen_eq {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    Classical.choose (exists_koszulTransitionNat D p) =
      CodexKoszulTransitionModel67.map (koszulModel D p) (koszulModel D (p+1)) := by
  exact ((Classical.choose_spec (exists_koszulTransitionNat D p)).2 _
    (CodexKoszulTransitionModel67.map_pure _ _)).symm

private theorem chosen_component_mono {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p q : ℕ) : Mono ((Classical.choose (exists_koszulTransitionNat D p)).f q) := by
  rw [chosen_eq]
  exact model_component_mono _ _ q

private theorem transition_mono {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    Mono (koszulTransition D p) := by
  apply HomologicalComplex.mono_of_mono_f
  intro q
  by_cases hq : 0 ≤ q
  · lift q to ℕ using hq
    change Mono ((HomologicalComplex.extendMap
      (Classical.choose (exists_koszulTransitionNat D p)) ComplexShape.embeddingUpNat).f (q : ℤ))
    have he := HomologicalComplex.extendMap_f
      (Classical.choose (exists_koszulTransitionNat D p)) ComplexShape.embeddingUpNat
      (i := q) (i' := (q : ℤ)) rfl
    letI := chosen_component_mono D p q
    exact (congrArg (fun f => Mono f) he).mpr inferInstance
  · have hz := (koszulModel D p).complex.isZero_extend_X ComplexShape.embeddingUpNat q (by
      intro n hn
      change (n : ℤ)=q at hn
      omega)
    exact ⟨fun a b _ => hz.eq_of_tgt a b⟩

end CodexKoszulMono68

theorem koszulTransition_mono {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) : Mono (koszulTransition D p) := by exact CodexKoszulMono68.transition_mono D p

def logarithmicWedgeMany {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) : ∀ q, (Fin q → LogarithmicForm D V 1) → LogarithmicForm D V q
  | 0, _ => ordinaryToLogSections D V 0 (holomorphicConstantForm X V 1)
  | q+1, a => by
      simpa only [Nat.add_comm 1 q] using
        logarithmicWedge D V (a 0) (logarithmicWedgeMany D V q (fun i => a i.succ))

def koszulPhiValue {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p q : ℕ) (V : Opens X.space)
    (f : Fin (p-q) → HolomorphicFunction X V)
    (y : Fin q → DivisorialGroupRationalRaw D V) : LogarithmicForm D V q :=
  (TateComplexLattice.periodBase ^ (q : ℤ))⁻¹ •
    logCoefficientMultiply D V q (∏ i, f i)
      (logarithmicWedgeMany D V q (fun i => dlogRationalRaw D V (y i)))

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
