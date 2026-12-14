import CodexAIGCSNCBranchOrderBasis
import CodexAIGCDivisorialCharacteristicRawRepresentative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.DivisorialCharacteristicBranchRepresentatives

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  DivisorialOrderMorphism DivisorialNormalizationOrders
  DivisorialCharacteristicRawRepresentative SNCPuncturedPolydiskCharts SNCBranchOrderBasis

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private def toOrder : divisorialCharacteristic D ⟶ orderSheaf D :=
  cokernel.desc (groupCompletionMap (divisorialUnitsInclusion D))
    (groupOrder D) (group_units_zero D)

private theorem toOrder_isIso : IsIso (toOrder D) := by
  let e := (TopCat.Sheaf.pushforward (ModuleCat ℤ) (map D)).mapIso
    (LocallyConstantIntegerSheaf.constantIso (normalization D))
  letI : IsIso (characteristicOrder D) := DivisorialCharacteristicProof.characteristicOrder_isIso D
  have h : toOrder D = characteristicOrder D ≫ e.hom := by
    change toOrder D = (toOrder D ≫ e.inv) ≫ e.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  infer_instance

private theorem raw_order :
    rawToCharacteristic D ≫ (toOrder D).hom = presheafOrder D := by
  unfold toOrder
  exact DivisorialCharacteristicRawRepresentative.formula D (orderSheaf D) (presheafOrder D) _

/-- Every local section of the actual characteristic is generated near the
center of a specified chart by its active holomorphic branch coordinates. -/
theorem locally_represents {x : X.space} (c : AdaptedChart D.component x)
    {V : Opens X.space} (s : (divisorialCharacteristic D).obj.obj (op V)) (hx : x ∈ V) :
    ∃ (W : Opens X.space) (hWV : W ≤ V) (hW : (W : Set X.space) ⊆ c.chart.val.source),
      x ∈ W ∧ ∃ n : ↥(activeCoordinates D c) → ℤ,
        (rawToCharacteristic D).app (op W) (groupClass D c W hW n) =
        (divisorialCharacteristic D).obj.map (homOfLE hWV).op s := by
  let q := toOrder D
  letI : IsIso q := toOrder_isIso D
  let t : LocallyConstant (over D V) ℤ := q.hom.app (op V) s
  obtain ⟨W,hWV,hW,hxW,n,hn⟩ := SNCBranchOrderBasis.locally_represents D c t hx
  let a := groupClass D c W hW n
  let E := sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat ℤ) ⋙
    (evaluation (Opens X.space)ᵒᵖ (ModuleCat ℤ)).obj (op W)
  haveI : IsIso (q.hom.app (op W)) := inferInstanceAs (IsIso (E.map q))
  refine ⟨W,hWV,hW,hxW,n,(ModuleCat.mono_iff_injective (q.hom.app (op W))).1 inferInstance ?_⟩
  have hr := ConcreteCategory.congr_hom (NatTrans.congr_app (raw_order D) (op W)) a
  have hres := ConcreteCategory.congr_hom (q.hom.naturality (homOfLE hWV).op) s
  change q.hom.app (op W) ((rawToCharacteristic D).app (op W) a) = completedOrder D W a at hr
  change q.hom.app (op W) ((divisorialCharacteristic D).obj.map (homOfLE hWV).op s) =
    (orderSheaf D).obj.map (homOfLE hWV).op t at hres
  exact hr.trans (hn.trans hres.symm)

#print axioms locally_represents

end CodexAIGC.DivisorialCharacteristicBranchRepresentatives
