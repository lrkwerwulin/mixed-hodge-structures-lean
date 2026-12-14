import CodexAIGCKoszulOpenStalkHomology
import CodexAIGCKoszulTopExteriorExact
import CodexAIGCClosedSingleDegreeChainMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open scoped TensorProduct

namespace CodexAIGC.KoszulZeroUnit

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
        · exact KoszulOpenStalkHomology.negative_term_isZero D 0 n hn'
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

#print axioms exists_stage_iso

end CodexAIGC.KoszulZeroUnit
