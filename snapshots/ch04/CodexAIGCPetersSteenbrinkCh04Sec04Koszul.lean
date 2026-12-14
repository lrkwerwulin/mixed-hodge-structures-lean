import CodexAIGCClosedSingleDegreeChainMap
import CodexAIGCConstantCoefficientExtension
import CodexAIGCHolomorphicResolution
import CodexAIGCKoszulBranchPhiNormalization
import CodexAIGCKoszulDiagonalTopQuasiIso
import CodexAIGCKoszulFiniteQuotientHomology
import CodexAIGCKoszulGeneratorDerivative
import CodexAIGCKoszulIntersectionCohomology
import CodexAIGCKoszulTopExteriorExact
import CodexAIGCKoszulTopSectionNormalization
import CodexAIGCKoszulWeightFactor
import CodexAIGCLogWeightGradeConcentration
import CodexAIGCLogWeightZeroComplex
import CodexAIGCNativeFlatSheafExtension
import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCScalarMateUnit
import CodexAIGCShortExactCochainMiddleQuasiIso


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

theorem exists_koszulPhiNat {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ∃! u : (koszulModel D p).complex ⟶
      ((restrict X.space (algebraMap ℚ ℂ)).mapHomologicalComplex (.up ℕ)).obj
        (logarithmicDeRhamNat D),
      ∀ (q : ℕ) (hq : q ≤ p) (V : Opens X.space) f y,
        ((u.f q).hom.app (op V)).hom
          ((koszulModel D p).toKoszulTerms.pure q hq V f y) =
        (((logSectionUnit D q).app (op V)).hom (koszulPhiValue D p q V f y)) :=
  CodexAIGC.KoszulPhiChain.exists_comparison D p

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
      u ≫ ((logWeight D).step p).arrow = koszulPhiComplexified D p :=
  CodexAIGC.KoszulWeightFactor.exists_factor D p (koszulPhiComplexified D p)

def koszulPhiWeight {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :=
  Classical.choose (exists_koszulPhiWeight D p)



theorem koszulComplex_cohomology {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (hq : q ≤ p) :
    Nonempty (
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) q).obj
        (koszulComplex D p)) ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionModel D q).map).obj
        (constantSheaf ℚ (multipleIntersectionModel D q).analytic.space)) :=
  CodexAIGC.KoszulIntersectionCohomology.formula D p q hq

namespace CodexKoszulAbove68

private theorem term {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p q : ℕ) (hq : p < q) : IsZero ((koszulComplex D p).X (q : ℤ)) := by
  exact ((koszulModel D p).above q hq).of_iso
    ((koszulModel D p).complex.extendXIso ComplexShape.embeddingUpNat rfl)

private theorem homology {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p q : ℕ) (hq : p < q) :
    IsZero ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) q).obj
      (koszulComplex D p)) := by
  exact ((koszulComplex D p).sc (q : ℤ)).isZero_homology_of_isZero_X₂ (term D p q hq)

end CodexKoszulAbove68

theorem koszulComplex_cohomology_above {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (hq : p < q) :
    IsZero ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) q).obj
      (koszulComplex D p)) := by exact CodexKoszulAbove68.homology D p q hq

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

end

/-! Canonical unit proof inlined after the original definitions to remove its native self-import. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open scoped TensorProduct

namespace CodexAIGC.FiniteKoszulInlineZeroUnit

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

variable {X : AnalyticManifold}

set_option maxHeartbeats 750000 in
private theorem component_isIso (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    IsIso (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (koszulPureTensor D 0 0 V Fin.elim0 Fin.elim0))) := by
  let M := HolomorphicFunction X V
  let N := DivisorialGroupRationalRaw D V
  let s : SymmetricPower ℚ (Fin 0) M ≃ₗ[ℚ] ℚ := KoszulTopExteriorExact.degreeZeroEquiv
  let t := exteriorPower.zeroEquiv ℚ N
  let e : KoszulRawTerm D 0 0 V ≃ₗ[ℚ] ℚ :=
    (TensorProduct.congr s t).trans (TensorProduct.lid ℚ ℚ)
  let one := koszulPureTensor D 0 0 V Fin.elim0 Fin.elim0
  have hs : s (SymmetricPower.tprod ℚ (Fin.elim0 : Fin 0 → M)) = 1 :=
    KoszulTopExteriorExact.degreeZeroEquiv_tprod _
  have he : e one = 1 := by
    change (TensorProduct.lid ℚ ℚ) ((TensorProduct.congr s t)
      (SymmetricPower.tprod ℚ (Fin.elim0 : Fin 0 → M) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ 0
        (Fin.elim0 : Fin 0 → N))) = 1
    rw [TensorProduct.congr_tmul, hs, exteriorPower.zeroEquiv_ιMulti]
    simp
  have hu : e.symm (1 : ℚ) = one :=
    (congrArg e.symm he).symm.trans (e.symm_apply_apply one)
  have eq : ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ one) = (e.symm.toModuleIso).hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change r • one = e.symm r
    calc
      _ = r • e.symm (1 : ℚ) := congrArg (fun u => r • u) hu.symm
      _ = e.symm (r • (1 : ℚ)) := (map_smul e.symm r (1 : ℚ)).symm
      _ = _ := by rw [smul_eq_mul, mul_one]
  rw [eq]
  infer_instance

set_option maxHeartbeats 650000 in
/-- The unit defined by the empty tensor gives an isomorphism from constants
to the original stage of total degree zero. -/
theorem exists_stage_iso (D : SimpleNormalCrossingDivisor X)
    (P : (Functor.const (Opens X.space)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ koszulTermPresheaf D 0 0)
    (hP : ∀ V : Opens X.space, P.app (op V) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (koszulPureTensor D 0 0 V Fin.elim0 Fin.elim0))) :
    ∃ u : constantComplex ℚ X.space ⟶ koszulComplex D 0, IsIso u ∧
      ∀ (V : Opens X.space) (r : ℚ),
        ((((singleObjXSelf (.up ℤ) 0 (constantSheaf ℚ X.space)).inv ≫
            u.f 0).hom.app (op V)).hom) (((constantSectionUnit ℚ X.space).app (op V)).hom r) =
        (((((koszulModel D 0).complex.extendXIso ComplexShape.embeddingUpNat
          (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv.hom.app
            (op V)).hom) (r • (koszulModel D 0).toKoszulTerms.pure 0 (by omega) V
              Fin.elim0 Fin.elim0)) := by
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)
  let l : constantSheaf ℚ X.space ⟶ koszulTermSheaf D 0 0 := F.map P
  letI (V : (Opens X.space)ᵒᵖ) : IsIso (P.app V) := by
    rw [show V = op V.unop from rfl, hP V.unop]
    exact component_isIso D V.unop
  letI : IsIso P := NatIso.isIso_of_isIso_app P
  letI : IsIso l := inferInstanceAs (IsIso (F.map P))
  let K := (koszulModel D 0).complex
  let C := koszulComplex D 0
  let s := singleObjXSelf (.up ℤ) 0 (constantSheaf ℚ X.space)
  let a := (koszulModel D 0).termIso 0 (by omega)
  let b := K.extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
  let u₀ : (constantComplex ℚ X.space).X 0 ⟶ C.X 0 := s.hom ≫ l ≫ a.inv ≫ b.inv
  have h1 : IsZero (C.X 1) := ((koszulModel D 0).above 1 (by omega)).of_iso
    (K.extendXIso ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f 1 = (1 : ℤ) from rfl))
  obtain ⟨u, hu, _⟩ := ClosedSingleDegreeChainMap.exists_map (constantSheaf ℚ X.space) C u₀
    (h1.eq_of_tgt _ _)
  haveI (n : ℤ) : IsIso (u.f n) := by
    by_cases hn : n = 0
    · subst n
      rw [hu]
      dsimp only [u₀]
      infer_instance
    · have hS := isZero_single_obj_X (.up ℤ) 0 (constantSheaf ℚ X.space) n hn
      have ht : IsZero (C.X n) := by
        by_cases hn' : n < 0
        · exact (koszulModel D 0).complex.isZero_extend_X ComplexShape.embeddingUpNat n
            (fun j h => by change (j : ℤ) = n at h; omega)
        · obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
          exact ((koszulModel D 0).above q (by omega)).of_iso
            (K.extendXIso ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl))
      exact isIso_of_source_target_iso_zero (u.f n) hS.isoZero ht.isoZero
  refine ⟨u, Hom.isIso_of_components u, ?_⟩
  intro V r
  have hl : constantSectionUnit ℚ X.space ≫ l.hom = P ≫ koszulTermUnit D 0 0 :=
    ((sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).unit.naturality P).symm
  have he : s.inv ≫ u.f 0 = l ≫ a.inv ≫ b.inv := by
    rw [hu]
    simp only [u₀, Iso.inv_hom_id_assoc]
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op V)) r
  change (l.hom.app (op V)).hom (((constantSectionUnit ℚ X.space).app (op V)).hom r) =
    ((koszulTermUnit D 0 0).app (op V)).hom ((P.app (op V)).hom r) at ha
  rw [hP V] at ha
  change (l.hom.app (op V)).hom (((constantSectionUnit ℚ X.space).app (op V)).hom r) =
    ((koszulTermUnit D 0 0).app (op V)).hom (r • koszulPureTensor D 0 0 V Fin.elim0 Fin.elim0) at ha
  rw [he]
  change (b.inv.hom.app (op V)).hom ((a.inv.hom.app (op V)).hom
    ((l.hom.app (op V)).hom (((constantSectionUnit ℚ X.space).app (op V)).hom r))) = _
  rw [ha]
  simp only [map_smul, KoszulTerms.pure, a, b, K, Nat.sub_self]


end CodexAIGC.FiniteKoszulInlineZeroUnit

end


/-! Inlined actual finite comparison proof: CodexAIGCKoszulTransitionComparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.FiniteKoszulInlineTransitionComparison

open NativeModuleSheaves NativeSheafCoefficients
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem prepend_eq {A : Type} {n : ℕ} (x : A) (f : Fin n → A) :
    prependFunction x f = Fin.cons x f := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [prependFunction]

/-- Adding the factor one leaves the exact normalized comparison generator unchanged. -/
theorem value_transition (p q : ℕ) (hq : q ≤ p) (V : Opens X.space)
    (f : Fin (p-q) → HolomorphicFunction X V) (y : Fin q → DivisorialGroupRationalRaw D V) :
    koszulPhiValue D (p+1) q V
      (fun j => prependFunction (1 : HolomorphicFunction X V) f
        (Fin.cast (by omega : (p+1)-q=(p-q)+1) j)) y =
      koszulPhiValue D p q V f y := by
  let e := finCongr (by omega : (p+1)-q=(p-q)+1)
  let g := prependFunction (1 : HolomorphicFunction X V) f
  have hp : (∏ j, g (e j)) = ∏ i, f i := by
    rw [Equiv.prod_comp e]
    change (∏ i, prependFunction (1 : HolomorphicFunction X V) f i) = _
    rw [prepend_eq, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
  unfold koszulPhiValue
  change _ • logCoefficientMultiply D V q (∏ j, g (e j)) _ = _
  rw [hp]

private theorem nat_comm (p : ℕ) :
    Classical.choose (exists_koszulTransitionNat D p) ≫
        Classical.choose (exists_koszulPhiNat D (p+1)) =
      Classical.choose (exists_koszulPhiNat D p) := by
  apply (Classical.choose_spec (exists_koszulPhiNat D p)).2
  intro q hq V f y
  let t := Classical.choose (exists_koszulTransitionNat D p)
  let b := Classical.choose (exists_koszulPhiNat D (p+1))
  change ((b.f q).hom.app (op V)).hom
      (((t.f q).hom.app (op V)).hom ((koszulModel D p).toKoszulTerms.pure q hq V f y)) = _
  rw [(Classical.choose_spec (exists_koszulTransitionNat D p)).1 q hq V f y,
    (Classical.choose_spec (exists_koszulPhiNat D (p+1))).1 q (by omega) V,
    value_transition D p q hq V f y]

set_option maxHeartbeats 600000 in
/-- The actual unit-prepending transition commutes with the original comparison. -/
theorem comm (p : ℕ) : koszulTransition D p ≫ koszulPhi D (p+1) = koszulPhi D p := by
  let E := ComplexShape.embeddingUpNat
  let K := (koszulModel D p).complex
  let K' := (koszulModel D (p+1)).complex
  let L := logarithmicDeRhamNat D
  let F := restrict X.space (algebraMap ℚ ℂ)
  let t := Classical.choose (exists_koszulTransitionNat D p)
  let a := Classical.choose (exists_koszulPhiNat D p)
  let b := Classical.choose (exists_koszulPhiNat D (p+1))
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn with j hj
    subst n
    have ht : (koszulTransition D p).f (j : ℤ) =
        (K.extendXIso E rfl).hom ≫ t.f j ≫ (K'.extendXIso E rfl).inv :=
      HomologicalComplex.extendMap_f t E rfl
    have ha : (koszulPhi D p).f (j : ℤ) =
        (K.extendXIso E rfl).hom ≫ a.f j ≫ F.map (L.extendXIso E rfl).inv :=
      (Classical.choose_spec (exists_koszulPhi D p)).1 j
    have hb : (koszulPhi D (p+1)).f (j : ℤ) =
        (K'.extendXIso E rfl).hom ≫ b.f j ≫ F.map (L.extendXIso E rfl).inv :=
      (Classical.choose_spec (exists_koszulPhi D (p+1))).1 j
    have hnat : t.f j ≫ b.f j = a.f j :=
      congrArg (fun g => g.f j) (nat_comm D p)
    change (koszulTransition D p).f (j : ℤ) ≫ (koszulPhi D (p+1)).f (j : ℤ) =
      (koszulPhi D p).f (j : ℤ)
    rw [ht, hb, ha]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change (K.extendXIso E rfl).hom ≫ t.f j ≫ b.f j ≫ F.map (L.extendXIso E rfl).inv =
      (K.extendXIso E rfl).hom ≫ a.f j ≫ F.map (L.extendXIso E rfl).inv
    rw [← Category.assoc (t.f j) (b.f j), hnat]
  · exact (K.isZero_extend_X E n (by
      intro j hj
      change (j : ℤ) = n at hj
      omega)).eq_of_src _ _

end CodexAIGC.FiniteKoszulInlineTransitionComparison

end


/-! Inlined actual finite comparison proof: CodexAIGCKoszulZeroPhiNormalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.FiniteKoszulInlineZeroPhiNormalization

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafCoefficients HolomorphicCoordinateFunctions

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem coefficient_one (V : Opens X.space) (q : ℕ)
    (a : LogarithmicForm D V q) : logCoefficientMultiply D V q 1 a = a := by
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e
  · rw [LogarithmicExteriorDerivative.coefficient_at D V 1 a e z hz]
    have hzV : z ∈ chartDomain X V e :=
      ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
    rw [value_from_coordinates e V 1 z hzV]
    exact one_smul ℂ _
  · exact ((logCoefficientMultiply D V q 1 a).val.property.1.1 e z hz).trans
      (a.val.property.1.1 e z hz).symm

theorem value_zero (V : Opens X.space) :
    koszulPhiValue D 0 0 V Fin.elim0 Fin.elim0 =
      ordinaryToLogSections D V 0 (holomorphicConstantForm X V 1) := by
  simp only [koszulPhiValue, Nat.cast_zero, Int.cast_zero, zpow_zero, inv_one,
    one_smul, Finset.univ_eq_empty, Finset.prod_empty]
  exact coefficient_one D V 0 _

private def ordinaryPresheaf : holomorphicFormPresheaf X 0 ⟶ logFormPresheaf D 0 where
  app V := ModuleCat.ofHom (ordinaryToLogSections D V.unop 0)
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e then
        (if z ∈ chartDomain X V.unop e then a.val e z else 0) else 0) =
      (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e then
        (if z ∈ chartDomain X ((U.unop : Set X.space) ∩ D.openComplement) e
          then a.val e z else 0) else 0)
    by_cases hz : z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e
    · have hU : z ∈ chartDomain X ((U.unop : Set X.space) ∩ D.openComplement) e :=
        ⟨hz.1, interior_mono (Set.inter_subset_inter_left _ (leOfHom f.unop)) hz.2⟩
      have hV : z ∈ chartDomain X V.unop e :=
        ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
      simp only [if_pos hz, if_pos hU, if_pos hV]
    · simp only [if_neg hz]

/-- The normalization is expressed using only the actual empty-tensor
unit formula and the specified degree-zero coefficient map. Thus the caller
can use its chosen canonical constant-complex comparison directly. -/
theorem stage_zero_phi
    (u₀ : constantComplex ℚ X.space ⟶ koszulComplex D 0)
    (hu₀ : ∀ (V : Opens X.space) (r : ℚ),
      ((((singleObjXSelf (.up ℤ) 0 (constantSheaf ℚ X.space)).inv ≫
          u₀.f 0).hom.app (op V)).hom) (((constantSectionUnit ℚ X.space).app (op V)).hom r) =
      (((((koszulModel D 0).complex.extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv.hom.app (op V)).hom)
          (r • (koszulModel D 0).toKoszulTerms.pure 0 (by omega) V Fin.elim0 Fin.elim0)))
    (β : constantComplex ℚ X.space ⟶
      (restrictComplex X.space (algebraMap ℚ ℂ)).obj (constantComplex ℂ X.space))
    (hβ : β.f 0 =
      (singleObjXSelf (.up ℤ) 0 (constantSheaf ℚ X.space)).hom ≫
        constantCoefficient X.space (algebraMap ℚ ℂ) ≫
          (restrict X.space (algebraMap ℚ ℂ)).map
            (singleObjXSelf (.up ℤ) 0 (constantSheaf ℂ X.space)).inv) :
    u₀ ≫ koszulPhi D 0 = β ≫
      (restrictComplex X.space (algebraMap ℚ ℂ)).map
        (holomorphicConstantAugmentation X ≫ ordinaryToLog D) := by
  let U := restrict X.space (algebraMap ℚ ℂ)
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let sQ := singleObjXSelf (.up ℤ) 0 (constantSheaf ℚ X.space)
  let sC := singleObjXSelf (.up ℤ) 0 (constantSheaf ℂ X.space)
  let b := (koszulModel D 0).complex.extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
  let eH := (holomorphicDeRhamNat X).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
  let eL := (logarithmicDeRhamNat D).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
  have hOrd : eH.inv ≫ (ordinaryToLog D).f 0 ≫ eL.hom = F.map (ordinaryPresheaf D) := by
    unfold ordinaryToLog
    change eH.inv ≫ (extendMap _ ComplexShape.embeddingUpNat).f 0 ≫ eL.hom = _
    rw [extendMap_f _ _ (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)]
    change eH.inv ≫ eH.hom ≫ F.map (ordinaryPresheaf D) ≫ eL.inv ≫ eL.hom = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hH : (holomorphicConstantAugmentation X).f 0 =
      sC.hom ≫ holomorphicConstantZero X ≫ eH.inv :=
    (Classical.choose_spec (exists_holomorphicConstantAugmentation X)).1
  have hR : sQ.inv ≫ (β ≫ (restrictComplex X.space (algebraMap ℚ ℂ)).map
      (holomorphicConstantAugmentation X ≫ ordinaryToLog D)).f 0 ≫ U.map eL.hom =
      constantCoefficient X.space (algebraMap ℚ ℂ) ≫
        U.map (holomorphicConstantZero X ≫ F.map (ordinaryPresheaf D)) := by
    change sQ.inv ≫ β.f 0 ≫ U.map ((holomorphicConstantAugmentation X).f 0 ≫
      (ordinaryToLog D).f 0) ≫ U.map eL.hom = _
    have hβ' : β.f 0 = sQ.hom ≫ constantCoefficient X.space (algebraMap ℚ ℂ) ≫ U.map sC.inv := hβ
    rw [hβ', hH]
    simp only [Category.assoc, ← U.map_comp, Iso.inv_hom_id_assoc]
    rw [hOrd]
  have hη : constantSectionUnit ℂ X.space ≫
      (holomorphicConstantZero X ≫ F.map (ordinaryPresheaf D)).hom =
      (holomorphicConstantZeroPresheaf X ≫ ordinaryPresheaf D) ≫ logSectionUnit D 0 := by
    change constantSectionUnit ℂ X.space ≫
      (F.map (holomorphicConstantZeroPresheaf X) ≫ F.map (ordinaryPresheaf D)).hom = _
    rw [← F.map_comp]
    exact ((sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.naturality
      (holomorphicConstantZeroPresheaf X ≫ ordinaryPresheaf D)).symm
  have hφ : b.inv ≫ (koszulPhi D 0).f 0 ≫ U.map eL.hom =
      (Classical.choose (exists_koszulPhiNat D 0)).f 0 := by
    have hf := (Classical.choose_spec (exists_koszulPhi D 0)).1 0
    change (koszulPhi D 0).f 0 = b.hom ≫
      (Classical.choose (exists_koszulPhiNat D 0)).f 0 ≫ U.map eL.inv at hf
    rw [hf]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← U.map_comp, Iso.inv_hom_id,
      U.map_id, Category.comp_id]
    exact Category.comp_id _
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi sQ.inv).mp
  apply (cancel_mono (U.map eL.hom)).mp
  let E := (sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).homEquiv
    ((Functor.const (Opens X.space)ᵒᵖ).obj (ModuleCat.of ℚ ℚ))
    (U.obj (logarithmicFormSheaf D 0))
  apply E.injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  change (_ : ℚ →ₗ[ℚ] _) = _
  apply LinearMap.ext_ring
  change (((sQ.inv ≫ (u₀ ≫ koszulPhi D 0).f 0 ≫ U.map eL.hom).hom.app V).hom
      (((constantSectionUnit ℚ X.space).app V).hom (1 : ℚ))) =
    (((sQ.inv ≫ (β ≫ (restrictComplex X.space (algebraMap ℚ ℂ)).map
      (holomorphicConstantAugmentation X ≫ ordinaryToLog D)).f 0 ≫ U.map eL.hom).hom.app V).hom
      (((constantSectionUnit ℚ X.space).app V).hom (1 : ℚ)))
  rw [hR]
  change (((koszulPhi D 0).f 0 ≫ U.map eL.hom).hom.app V).hom
      (((sQ.inv ≫ u₀.f 0).hom.app V).hom (((constantSectionUnit ℚ X.space).app V).hom (1 : ℚ))) = _
  have h₀ : (((sQ.inv ≫ u₀.f 0).hom.app V).hom
      (((constantSectionUnit ℚ X.space).app V).hom (1 : ℚ))) =
      (b.inv.hom.app V).hom
        ((koszulModel D 0).toKoszulTerms.pure 0 (by omega) V.unop Fin.elim0 Fin.elim0) := by
    simpa only [one_smul] using hu₀ V.unop 1
  rw [h₀]
  change (((b.inv ≫ (koszulPhi D 0).f 0 ≫ U.map eL.hom).hom.app V).hom
      ((koszulModel D 0).toKoszulTerms.pure 0 (by omega) V.unop Fin.elim0 Fin.elim0)) = _
  rw [hφ]
  have hNat := (Classical.choose_spec (exists_koszulPhiNat D 0)).1 0 (by omega)
    V.unop Fin.elim0 Fin.elim0
  change (((Classical.choose (exists_koszulPhiNat D 0)).f 0).hom.app V).hom
      ((koszulModel D 0).toKoszulTerms.pure 0 (by omega) V.unop Fin.elim0 Fin.elim0) =
    ((logSectionUnit D 0).app V).hom
      (koszulPhiValue D 0 0 V.unop Fin.elim0 Fin.elim0) at hNat
  refine hNat.trans ?_
  change ((logSectionUnit D 0).app V).hom
      (koszulPhiValue D 0 0 V.unop Fin.elim0 Fin.elim0) =
    ((holomorphicConstantZero X ≫ F.map (ordinaryPresheaf D)).hom.app V).hom
      (((constantCoefficient X.space (algebraMap ℚ ℂ)).hom.app V).hom
        (((constantSectionUnit ℚ X.space).app V).hom (1 : ℚ)))
  have hCC : (((constantCoefficient X.space (algebraMap ℚ ℂ)).hom.app V).hom
      (((constantSectionUnit ℚ X.space).app V).hom (1 : ℚ))) =
      ((constantSectionUnit ℂ X.space).app V).hom (1 : ℂ) := by
    have hc : (((constantCoefficient X.space (algebraMap ℚ ℂ)).hom.app V).hom
        (((constantSectionUnit ℚ X.space).app V).hom (1 : ℚ))) =
        ((constantSectionUnit ℂ X.space).app V).hom ((algebraMap ℚ ℂ) (1 : ℚ)) :=
      (Classical.choose_spec (exists_constantCoefficient X.space (algebraMap ℚ ℂ))).1 V.unop 1
    exact hc.trans (congrArg (((constantSectionUnit ℂ X.space).app V).hom)
      (algebraMap ℚ ℂ).map_one)
  have hηV : ((holomorphicConstantZero X ≫ F.map (ordinaryPresheaf D)).hom.app V).hom
      (((constantSectionUnit ℂ X.space).app V).hom (1 : ℂ)) =
      ((logSectionUnit D 0).app V).hom
        (ordinaryToLogSections D V.unop 0 (holomorphicConstantForm X V.unop 1)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hη V) (1 : ℂ)
  exact (congrArg (((logSectionUnit D 0).app V).hom) (value_zero D V.unop)).trans
    (hηV.symm.trans (congrArg
      (((holomorphicConstantZero X ≫ F.map (ordinaryPresheaf D)).hom.app V).hom) hCC.symm))

end CodexAIGC.FiniteKoszulInlineZeroPhiNormalization

end


/-! Inlined actual finite comparison proof: CodexAIGCKoszulZeroComparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.FiniteKoszulInlineZeroComparison

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafCoefficients

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private def constantsPresheaf :
    (Functor.const (Opens X.space)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ koszulTermPresheaf D 0 0 where
  app V := ModuleCat.ofHom
    (LinearMap.toSpanSingleton ℚ _ (koszulPureTensor D 0 0 V.unop Fin.elim0 Fin.elim0))
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change ℚ at r
    let h : W.unop ≤ V.unop := leOfHom f.unop
    let L := Classical.choose (exists_koszulRawRestriction D 0 0 h)
    change r • koszulPureTensor D 0 0 W.unop Fin.elim0 Fin.elim0 =
      L (r • koszulPureTensor D 0 0 V.unop Fin.elim0 Fin.elim0)
    rw [map_smul]
    have hL := (Classical.choose_spec (exists_koszulRawRestriction D 0 0 h)).1
      Fin.elim0 Fin.elim0
    have he : L (koszulPureTensor D 0 0 V.unop Fin.elim0 Fin.elim0) =
        koszulPureTensor D 0 0 W.unop Fin.elim0 Fin.elim0 := by
      refine hL.trans ?_
      congr 1 <;> exact Subsingleton.elim _ _
    rw [he]

/-- The actual zero-weight comparison is a quasi-isomorphism, using the
empty-tensor unit and the genuine holomorphic de Rham resolution. -/
theorem quasiIso : QuasiIso (koszulPhiWeight D 0) := by
  let f := algebraMap ℚ ℂ
  let F := extendComplex X.space f
  let G := restrictComplex X.space f
  let β := ConstantCoefficientExtension.complexCoefficient (R := ℚ) (S := ℂ) X.space
  let κ := (ConstantCoefficientExtension.complexIso (R := ℚ) (S := ℂ) X.space).hom
  let a := holomorphicConstantAugmentation X
  let i := ((logWeight D).step (0 : ℤ)).arrow
  obtain ⟨u₀, hu₀, h₀⟩ := FiniteKoszulInlineZeroUnit.exists_stage_iso D (constantsPresheaf D) (fun _ => rfl)
  letI : IsIso u₀ := hu₀
  obtain ⟨e, he⟩ := LogWeightZeroComplex.exists_iso D
  have he' : e.hom ≫ i = ordinaryToLog D := he
  have hz : u₀ ≫ koszulPhi D 0 = β ≫ G.map (a ≫ ordinaryToLog D) :=
    FiniteKoszulInlineZeroPhiNormalization.stage_zero_phi D u₀ h₀ β
      (ConstantCoefficientExtension.complexCoefficient_f_zero X.space)
  have hfac : koszulPhiWeight D 0 ≫ i =
      F.map (koszulPhi D 0) ≫ complexCounit X.space f (logarithmicDeRham D) :=
    (Classical.choose_spec (exists_koszulPhiWeight D 0)).1
  have hn : F.map (G.map (a ≫ ordinaryToLog D)) ≫
      complexCounit X.space f (logarithmicDeRham D) =
      complexCounit X.space f (constantComplex ℂ X.space) ≫ (a ≫ ordinaryToLog D) := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact counit_naturality X.space f ((a ≫ ordinaryToLog D).f n)
  have hm : F.map β ≫ complexCounit X.space f (constantComplex ℂ X.space) = κ :=
    ConstantCoefficientExtension.complex_mate X.space
  have h : F.map u₀ ≫ koszulPhiWeight D 0 = κ ≫ a ≫ e.hom := by
    apply (cancel_mono i).mp
    calc
      (F.map u₀ ≫ koszulPhiWeight D 0) ≫ i =
          F.map (u₀ ≫ koszulPhi D 0) ≫ complexCounit X.space f (logarithmicDeRham D) := by
        rw [Category.assoc, hfac, ← Category.assoc, ← F.map_comp]
      _ = F.map (β ≫ G.map (a ≫ ordinaryToLog D)) ≫
          complexCounit X.space f (logarithmicDeRham D) := by rw [hz]
      _ = (F.map β ≫ complexCounit X.space f (constantComplex ℂ X.space)) ≫
          a ≫ ordinaryToLog D := by rw [F.map_comp, Category.assoc, hn, Category.assoc]
      _ = (κ ≫ a ≫ e.hom) ≫ i := by rw [hm, Category.assoc, Category.assoc, he']
  letI : IsIso κ := by dsimp only [κ]; infer_instance
  letI : QuasiIso a := HolomorphicResolution.quasiIso X
  letI : QuasiIso (F.map u₀ ≫ koszulPhiWeight D 0) :=
    h.symm ▸ (inferInstance : QuasiIso (κ ≫ a ≫ e.hom))
  exact quasiIso_of_comp_left (F.map u₀) (koszulPhiWeight D 0)

end CodexAIGC.FiniteKoszulInlineZeroComparison

end


/-! Inlined actual finite comparison proof: CodexAIGCKoszulWeightScalarNormalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.FiniteKoszulInlineWeightScalarNormalization

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafCoefficients
open KoszulBranchDlogNormalization KoszulBranchPhiNormalization

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- The chosen weight factor is normalized on the genuine scalar-extension
unit by the original rational comparison, rather than by an arbitrary isomorphism. -/
theorem actual_unit_factor (p : ℕ) :
    complexUnit X.space (algebraMap ℚ ℂ) (koszulComplex D p) ≫
      (restrictComplex X.space (algebraMap ℚ ℂ)).map (koszulPhiWeight D p) ≫
      (restrictComplex X.space (algebraMap ℚ ℂ)).map ((logWeight D).step p).arrow =
        koszulPhi D p :=
  ScalarMateUnit.unit_factor X.space (algebraMap ℚ ℂ) (koszulPhi D p)
    (koszulPhiWeight D p) ((logWeight D).step p).arrow
    (Classical.choose_spec (exists_koszulPhiWeight D p)).1

/-- The actual integer-indexed, complexified weight map on scalar-unit
generators has exactly its defining logarithmic section value. -/
theorem integer_generator (p q : ℕ) (hq : q ≤ p) (W : Opens X.space) f y :
    ((((koszulModel D p).complex.extendXIso ComplexShape.embeddingUpNat rfl).inv ≫
      (complexUnit X.space (algebraMap ℚ ℂ) (koszulComplex D p) ≫
        (restrictComplex X.space (algebraMap ℚ ℂ)).map (koszulPhiWeight D p) ≫
        (restrictComplex X.space (algebraMap ℚ ℂ)).map ((logWeight D).step p).arrow).f (q : ℤ) ≫
      (restrict X.space (algebraMap ℚ ℂ)).map
        ((logarithmicDeRhamNat D).extendXIso ComplexShape.embeddingUpNat rfl).hom).hom.app
          (op W)).hom
      ((koszulModel D p).toKoszulTerms.pure q hq W f y) =
      ((logSectionUnit D q).app (op W)).hom (koszulPhiValue D p q W f y) := by
  rw [actual_unit_factor]
  have h := (Classical.choose_spec (exists_koszulPhi D p)).1 q
  change (koszulPhi D p).f (q : ℤ) = _ at h
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
    Category.comp_id]
  change (((Classical.choose (exists_koszulPhiNat D p)).f q).hom.app (op W)).hom
      ((koszulModel D p).toKoszulTerms.pure q hq W f y) = _
  exact (Classical.choose_spec (exists_koszulPhiNat D p)).1 q hq W f y

end CodexAIGC.FiniteKoszulInlineWeightScalarNormalization

end


/-! Inlined actual finite comparison proof: CodexAIGCKoszulFiniteComparisonInduction. -/
/-! SOURCE CANDIDATE, NOT NATIVE-CHECKED.
Actual finite-stage comparison and its actual cokernel comparison.
The final induction retains the explicit obligation that each actual
quotient comparison is a quasi-isomorphism. No theorem_4_15 is invoked.
This prototype refers to the existing Sec04Koszul definitions; final book
integration must inline these proof bodies after those definitions and
before theorem_4_15, rather than introduce a reverse import cycle.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.FiniteKoszulInlineComparisonInduction
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev extension := extendComplex X.space (algebraMap ℚ ℂ)

abbrev transition (p : ℕ) := (extension (X := X)).map (koszulTransition D p)

def previousStepIso (p : ℕ) :
    ((logWeight D).step (p : ℤ) : Complex ℂ X.space) ≅
      ((logWeight D).step (((p+1 : ℕ) : ℤ)-1) : Complex ℂ X.space) :=
  eqToIso (congrArg (fun m : ℤ => ((logWeight D).step m : Complex ℂ X.space))
    (by omega : (p : ℤ) = ((p+1 : ℕ) : ℤ)-1))

def previousComparison (p : ℕ) := koszulPhiWeight D p ≫ (previousStepIso D p).hom

private theorem cast_subobject_arrow {C : Type*} [Category* C] {A : C}
    (W : ℤ → Subobject A) {a b : ℤ} (h : a = b) :
    eqToHom (congrArg (fun m => (W m : C)) h) ≫ (W b).arrow = (W a).arrow := by
  subst b
  simp

theorem previousComparison_arrow (p : ℕ) :
    previousComparison D p ≫ ((logWeight D).step (((p+1 : ℕ) : ℤ)-1)).arrow =
      koszulPhiWeight D p ≫ ((logWeight D).step (p : ℤ)).arrow := by
  let h : (p : ℤ) = ((p+1 : ℕ) : ℤ)-1 := by omega
  change (koszulPhiWeight D p ≫ eqToHom
      (congrArg (fun m : ℤ => ((logWeight D).step m : Complex ℂ X.space)) h)) ≫
        ((logWeight D).step (((p+1 : ℕ) : ℤ)-1)).arrow = _
  exact (Category.assoc _ _ _).trans
    (congrArg (fun u => koszulPhiWeight D p ≫ u)
      (cast_subobject_arrow (logWeight D).step h))

theorem complexified_comm (p : ℕ) :
    transition D p ≫ koszulPhiComplexified D (p+1) = koszulPhiComplexified D p := by
  let F := extension (X := X)
  change F.map (koszulTransition D p) ≫
      (F.map (koszulPhi D (p+1)) ≫
        complexCounit X.space (algebraMap ℚ ℂ) (logarithmicDeRham D)) =
    F.map (koszulPhi D p) ≫
      complexCounit X.space (algebraMap ℚ ℂ) (logarithmicDeRham D)
  rw [← Category.assoc, ← F.map_comp, FiniteKoszulInlineTransitionComparison.comm]

theorem weight_square (p : ℕ) :
    transition D p ≫ koszulPhiWeight D (p+1) =
      previousComparison D p ≫ (logWeight D).gradedInclusion ((p+1 : ℕ) : ℤ) := by
  let m : ℤ := ((p+1 : ℕ) : ℤ)
  let a := ((logWeight D).step m).arrow
  have hnext := (Classical.choose_spec (exists_koszulPhiWeight D (p+1))).1
  have hprev := (Classical.choose_spec (exists_koszulPhiWeight D p)).1
  apply (cancel_mono a).1
  calc
    (transition D p ≫ koszulPhiWeight D (p+1)) ≫ a =
        transition D p ≫ (koszulPhiWeight D (p+1) ≫ a) := Category.assoc _ _ _
    _ = transition D p ≫ koszulPhiComplexified D (p+1) :=
      congrArg (fun u => transition D p ≫ u) hnext
    _ = koszulPhiComplexified D p := complexified_comm D p
    _ = koszulPhiWeight D p ≫ ((logWeight D).step (p : ℤ)).arrow := hprev.symm
    _ = previousComparison D p ≫ ((logWeight D).step (m-1)).arrow :=
      (previousComparison_arrow D p).symm
    _ = (previousComparison D p ≫ (logWeight D).gradedInclusion m) ≫ a := by
      rw [Category.assoc]
      exact congrArg (fun u => previousComparison D p ≫ u)
        (Subobject.ofLE_arrow ((logWeight D).monotone (show m-1 ≤ m by omega))).symm

theorem transition_mono (p : ℕ) : Mono (transition D p) := by
  let E := extend X.space (algebraMap ℚ ℂ)
  letI : PreservesFiniteLimits E := nativeFlatExtension_preservesFiniteLimits X.space
    (algebraMap ℚ ℂ) (RingHom.flat_algebraMap_iff.mpr inferInstance)
  letI : Mono (koszulTransition D p) := koszulTransition_mono D p
  apply HomologicalComplex.mono_of_mono_f
  intro n
  letI : Mono ((koszulTransition D p).f n) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval (ModuleSheaf ℚ X.space) (.up ℤ) n).map
      (koszulTransition D p)))
  change Mono (E.map ((koszulTransition D p).f n))
  infer_instance

abbrev sourceSequence (p : ℕ) := ShortComplex.cokernelSequence (transition D p)

abbrev targetSequence (p : ℕ) :=
  ShortComplex.cokernelSequence ((logWeight D).gradedInclusion ((p+1 : ℕ) : ℤ))

theorem source_shortExact (p : ℕ) : (sourceSequence D p).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) ?_ ?_
  · change Mono (transition D p)
    exact transition_mono D p
  · change Epi (cokernel.π (transition D p))
    infer_instance

theorem target_shortExact (p : ℕ) : (targetSequence D p).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) ?_ ?_
  · change Mono ((logWeight D).gradedInclusion ((p+1 : ℕ) : ℤ))
    dsimp only [Increasing.gradedInclusion]
    infer_instance
  · change Epi (cokernel.π ((logWeight D).gradedInclusion ((p+1 : ℕ) : ℤ)))
    infer_instance

def quotientComparison (p : ℕ) :
    cokernel (transition D p) ⟶ (logWeight D).graded ((p+1 : ℕ) : ℤ) :=
  cokernel.desc (transition D p)
    (koszulPhiWeight D (p+1) ≫ (logWeight D).gradedProjection ((p+1 : ℕ) : ℤ)) (by
      rw [← Category.assoc, weight_square, Category.assoc]
      change previousComparison D p ≫
        ((logWeight D).gradedInclusion ((p+1 : ℕ) : ℤ) ≫
          cokernel.π ((logWeight D).gradedInclusion ((p+1 : ℕ) : ℤ))) = 0
      rw [cokernel.condition, comp_zero])

theorem quotientComparison_projection (p : ℕ) :
    cokernel.π (transition D p) ≫ quotientComparison D p =
      koszulPhiWeight D (p+1) ≫ (logWeight D).gradedProjection ((p+1 : ℕ) : ℤ) :=
  cokernel.π_desc _ _ _

def comparison (p : ℕ) : sourceSequence D p ⟶ targetSequence D p :=
  ShortComplex.homMk (previousComparison D p) (koszulPhiWeight D (p+1))
    (quotientComparison D p) (weight_square D p).symm
      (quotientComparison_projection D p).symm

theorem finite_step (p : ℕ) (hprevious : QuasiIso (koszulPhiWeight D p))
    (hquotient : QuasiIso (quotientComparison D p)) : QuasiIso (koszulPhiWeight D (p+1)) := by
  letI := hprevious
  have hleft : QuasiIso (previousComparison D p) := by
    dsimp only [previousComparison]
    infer_instance
  exact NativeCochainMiddleQuasiIso.quasiIso_middle (comparison D p)
    (source_shortExact D p) (target_shortExact D p) hleft hquotient

theorem finite_from_quotientComparisons
    (hquotient : ∀ p : ℕ, QuasiIso (quotientComparison D p)) (p : ℕ) :
    QuasiIso (koszulPhiWeight D p) := by
  induction p with
  | zero => exact FiniteKoszulInlineZeroComparison.quasiIso D
  | succ p ih => exact finite_step D p ih (hquotient p)

end CodexAIGC.FiniteKoszulInlineComparisonInduction

end


/-! Inlined actual finite comparison proof: CodexAIGCKoszulFiniteQuotientReduction. -/
/-! SOURCE CANDIDATE, NOT NATIVE-CHECKED.
Reduce the actual quotient quasi-isomorphism to the actual top-degree
projection of Phi. Source concentration and its projection isomorphism
come from the proved finite transition calculation, transported through
actual flat extension and the actual preserved-cokernel square. Target
concentration is the existing logarithmic weight-grade theorem.
The top projected comparison remains the explicit outstanding input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.FiniteKoszulInlineQuotientReduction
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04 FiniteKoszulInlineComparisonInduction

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

def quotientExtensionIso (p : ℕ) :
    (extension (X := X)).obj (KoszulFiniteQuotientHomology.quotient D p) ≅
      cokernel (transition D p) := by
  letI : PreservesFiniteColimits (extension (X := X)) := by
    dsimp only [extension, extendComplex]
    infer_instance
  exact PreservesCokernel.iso (extension (X := X)) (koszulTransition D p)

theorem source_homology_zero (p : ℕ) (n : ℤ) (hn : n ≠ ((p+1 : ℕ) : ℤ)) :
    IsZero ((cokernel (transition D p)).homology n) := by
  let E := extend X.space (algebraMap ℚ ℂ)
  let Q := KoszulFiniteQuotientHomology.quotient D p
  letI : E.PreservesHomology := nativeFlatExtension_preservesHomology X.space
    (algebraMap ℚ ℂ) (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have e : ((extension (X := X)).obj Q).homology n ≅ E.obj (Q.homology n) :=
    (Q.sc n).mapHomologyIso E
  have hz : IsZero (E.obj (Q.homology n)) :=
    E.map_isZero (KoszulFiniteQuotientHomology.homology_zero D p n hn)
  exact (hz.of_iso e).of_iso
    (((homologyFunctor (ModuleSheaf ℂ X.space) (.up ℤ) n).mapIso
      (quotientExtensionIso D p)).symm)

theorem projection_quasiIsoAt (p : ℕ) :
    QuasiIsoAt (cokernel.π (transition D p)) ((p+1 : ℕ) : ℤ) := by
  let E := extend X.space (algebraMap ℚ ℂ)
  let F := extension (X := X)
  let m : ℤ := ((p+1 : ℕ) : ℤ)
  letI : PreservesFiniteColimits F := by
    dsimp only [F, extension, extendComplex]
    infer_instance
  letI : E.PreservesHomology := nativeFlatExtension_preservesHomology X.space
    (algebraMap ℚ ℂ) (RingHom.flat_algebraMap_iff.mpr inferInstance)
  letI : QuasiIsoAt (cokernel.π (koszulTransition D p)) m :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).2
      (KoszulFiniteQuotientHomology.projection_isIso D p)
  letI : QuasiIsoAt (F.map (cokernel.π (koszulTransition D p))) m :=
    HomologicalComplex.quasiIsoAt_map_of_preservesHomology
      (cokernel.π (koszulTransition D p)) E m
  have hi : QuasiIsoAt
      (F.map (cokernel.π (koszulTransition D p)) ≫ (quotientExtensionIso D p).hom) m :=
    inferInstance
  have he : F.map (cokernel.π (koszulTransition D p)) ≫ (quotientExtensionIso D p).hom =
      cokernel.π (transition D p) :=
    PreservesCokernel.π_iso_hom F (koszulTransition D p)
  exact he ▸ hi

theorem quotient_top_of_projection (p : ℕ)
    (htop : QuasiIsoAt
      (koszulPhiWeight D (p+1) ≫ (logWeight D).gradedProjection ((p+1 : ℕ) : ℤ))
      ((p+1 : ℕ) : ℤ)) :
    QuasiIsoAt (quotientComparison D p) ((p+1 : ℕ) : ℤ) := by
  letI := projection_quasiIsoAt D p
  letI : QuasiIsoAt (cokernel.π (transition D p) ≫ quotientComparison D p)
      ((p+1 : ℕ) : ℤ) := (quotientComparison_projection D p).symm ▸ htop
  exact quasiIsoAt_of_comp_left (cokernel.π (transition D p)) (quotientComparison D p) _

theorem quotient_quasiIso_of_top (p : ℕ)
    (htop : QuasiIsoAt
      (koszulPhiWeight D (p+1) ≫ (logWeight D).gradedProjection ((p+1 : ℕ) : ℤ))
      ((p+1 : ℕ) : ℤ)) : QuasiIso (quotientComparison D p) := by
  rw [quasiIso_iff]
  intro n
  by_cases hn : n = ((p+1 : ℕ) : ℤ)
  · subst n
    exact quotient_top_of_projection D p htop
  · apply (quasiIsoAt_iff_isIso_homologyMap _ _).2
    exact (source_homology_zero D p n hn).isIso
      (LogWeightGradeConcentration.homology_zero D ((p+1 : ℕ) : ℤ) n hn) _

theorem finite_from_topProjections
    (htop : ∀ p : ℕ, QuasiIsoAt
      (koszulPhiWeight D (p+1) ≫ (logWeight D).gradedProjection ((p+1 : ℕ) : ℤ))
      ((p+1 : ℕ) : ℤ)) (p : ℕ) : QuasiIso (koszulPhiWeight D p) :=
  finite_from_quotientComparisons D (fun k => quotient_quasiIso_of_top D k (htop k)) p

end CodexAIGC.FiniteKoszulInlineQuotientReduction

end


/-! Inlined actual finite comparison proof: CodexAIGCKoszulActualTopPureFormula. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace

namespace CodexAIGC.FiniteKoszulInlineActualTopPureFormula

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- The real chosen original weight comparison satisfies the low-level
unit-section formula, without using theorem 4.15 or its conclusion. -/
theorem actual (p : ℕ) :
    KoszulTopSectionNormalization.PureFormula D p (koszulPhiWeight D p) := by
  intro V y
  have h := FiniteKoszulInlineWeightScalarNormalization.integer_generator D p p (le_refl p)
    V (fun _ => 1) y
  exact h

theorem projected_quasiIsoAt (m : ℕ) :
    _root_.QuasiIsoAt
      (koszulPhiWeight D (m+1) ≫ (logWeight D).gradedProjection ((m+1 : ℕ) : ℤ))
        ((m+1 : ℕ) : ℤ) :=
  KoszulDiagonalTopQuasiIso.quasiIsoAt D m (koszulPhiWeight D (m+1)) (actual D (m+1))

end CodexAIGC.FiniteKoszulInlineActualTopPureFormula

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

/-- Theorem 4.15. A genuine quasi-isomorphism of actual sheaf complexes,
not a proposition used to define the Koszul input data. -/
theorem theorem_4_15 {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) : QuasiIso (koszulPhiWeight D p) := by
  exact CodexAIGC.FiniteKoszulInlineQuotientReduction.finite_from_topProjections D
    (fun m => CodexAIGC.FiniteKoszulInlineActualTopPureFormula.projected_quasiIsoAt D m) p

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
end

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.theorem_4_15
