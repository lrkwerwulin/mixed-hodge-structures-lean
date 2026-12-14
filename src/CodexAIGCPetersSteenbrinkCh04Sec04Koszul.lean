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

theorem exists_koszulComplexModel {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    Nonempty (KoszulComplexModel D p) := by sorry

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

theorem exists_koszulTransitionNat {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ∃! u : (koszulModel D p).complex ⟶ (koszulModel D (p+1)).complex,
      ∀ (q : ℕ) (hq : q ≤ p) (V : Opens X.space)
        (f : Fin (p-q) → HolomorphicFunction X V)
        (y : Fin q → DivisorialGroupRationalRaw D V),
        ((u.f q).hom.app (op V)).hom
          ((koszulModel D p).toKoszulTerms.pure q hq V f y) =
        (koszulModel D (p+1)).toKoszulTerms.pure q (by omega) V
          (fun j => prependFunction (1 : HolomorphicFunction X V) f (Fin.cast (by omega : (p+1)-q=(p-q)+1) j)) y := by sorry

def koszulTransition {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    koszulComplex D p ⟶ koszulComplex D (p+1) :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf ℚ X.space)).map
    (Classical.choose (exists_koszulTransitionNat D p))

theorem koszulTransition_mono {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) : Mono (koszulTransition D p) := by sorry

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

theorem exists_koszulPhiNat {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ∃! u : (koszulModel D p).complex ⟶
      ((restrict X.space (algebraMap ℚ ℂ)).mapHomologicalComplex (.up ℕ)).obj
        (logarithmicDeRhamNat D),
      ∀ (q : ℕ) (hq : q ≤ p) (V : Opens X.space) f y,
        ((u.f q).hom.app (op V)).hom
          ((koszulModel D p).toKoszulTerms.pure q hq V f y) =
        (((logSectionUnit D q).app (op V)).hom (koszulPhiValue D p q V f y)) := by sorry

theorem exists_koszulPhi {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ∃! u : koszulComplex D p ⟶
      (restrictComplex X.space (algebraMap ℚ ℂ)).obj (logarithmicDeRham D),
      ∀ q : ℕ,
        u.f q =
          ((koszulModel D p).complex.extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
            (Classical.choose (exists_koszulPhiNat D p)).f q ≫
              (restrict X.space (algebraMap ℚ ℂ)).map
                ((logarithmicDeRhamNat D).extendXIso ComplexShape.embeddingUpNat rfl).inv :=
  by
    let F := restrict X.space (algebraMap ℚ ℂ)
    letI : F.Additive := restrict_additive X.space (algebraMap ℚ ℂ)
    letI : F.PreservesZeroMorphisms := by infer_instance
    let L := logarithmicDeRhamNat D
    let a := Classical.choose (exists_koszulPhiNat D p)
    let u : koszulComplex D p ⟶
        (restrictComplex X.space (algebraMap ℚ ℂ)).obj (logarithmicDeRham D) :=
      CodexAIGC.ExtendToFunctorMap.map F L ComplexShape.embeddingUpNat a
    have hu (q : ℕ) : u.f q =
        ((koszulModel D p).complex.extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
          a.f q ≫ F.map ((logarithmicDeRhamNat D).extendXIso ComplexShape.embeddingUpNat rfl).inv :=
      CodexAIGC.ExtendToFunctorMap.map_f F L ComplexShape.embeddingUpNat a q
    refine ⟨u,hu,?_⟩
    intro v hv
    apply HomologicalComplex.Hom.ext
    funext n
    by_cases hn : 0 ≤ n
    · have h := (hv n.toNat).trans (hu n.toNat).symm
      have he : (n.toNat : ℤ) = n := by omega
      exact Eq.mp (congrArg (fun k : ℤ => v.f k = u.f k) he) h
    · exact ((koszulModel D p).complex.isZero_extend_X ComplexShape.embeddingUpNat n (by
        intro q hq
        change (q : ℤ) = n at hq
        omega)).eq_of_src _ _

def koszulPhi {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :=
  Classical.choose (exists_koszulPhi D p)

def koszulPhiComplexified {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    (extendComplex X.space (algebraMap ℚ ℂ)).obj (koszulComplex D p) ⟶
      logarithmicDeRham D :=
  (extendComplex X.space (algebraMap ℚ ℂ)).map (koszulPhi D p) ≫
    complexCounit X.space (algebraMap ℚ ℂ) (logarithmicDeRham D)

theorem exists_koszulPhiWeight {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ∃! u : (extendComplex X.space (algebraMap ℚ ℂ)).obj (koszulComplex D p) ⟶
      ((logWeight D).step p : NativeSheafFilteredComplexData.Complex ℂ X.space),
      u ≫ ((logWeight D).step p).arrow = koszulPhiComplexified D p := by sorry

def koszulPhiWeight {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :=
  Classical.choose (exists_koszulPhiWeight D p)

/-- Theorem 4.15. A genuine quasi-isomorphism of actual sheaf complexes,
not a proposition used to define the Koszul input data. -/
theorem theorem_4_15 {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) : QuasiIso (koszulPhiWeight D p) := by sorry

theorem koszulComplex_cohomology {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (hq : q ≤ p) :
    Nonempty (
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) q).obj
        (koszulComplex D p)) ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionModel D q).map).obj
        (constantSheaf ℚ (multipleIntersectionModel D q).analytic.space)) := by sorry

theorem koszulComplex_cohomology_above {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (hq : p < q) :
    IsZero ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) q).obj
      (koszulComplex D p)) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
