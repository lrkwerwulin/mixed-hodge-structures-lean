import CodexAIGCLocallyConstantModuleSheaf
import CodexAIGCIntersectionDeterminant
import CodexAIGCExteriorPowerStalk
import CodexAIGCPetersSteenbrinkCh04Sec02Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.KoszulIntersectionPresheaf

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold}

private def selected {D : SimpleNormalCrossingDivisor X} {q : ℕ}
    (I : IntersectionIndex D q) (j : Fin q) : Fin D.count :=
  I.val.orderEmbOfFin I.prop j

private theorem selected_mem {D : SimpleNormalCrossingDivisor X} {q : ℕ}
    (I : IntersectionIndex D q) (j : Fin q) : selected I j ∈ I.val :=
  Finset.orderEmbOfFin_mem I.val I.prop j

private def singleton {D : SimpleNormalCrossingDivisor X} (i : Fin D.count) :
    IntersectionIndex D 1 := ⟨{i}, Finset.card_singleton i⟩

private def componentMap {D : SimpleNormalCrossingDivisor X} {q : ℕ}
    (I : IntersectionIndex D q) (j : Fin q) :
    intersectionSpace D I.val ⟶ intersectionSpace D (singleton (D := D) (selected I j)).val := by
  let i := selected I j
  have hi (x : intersectionSpace D I.val) : x.val ∈ intersectionSet D {i} := by
    intro k hk
    have h : k = i := Finset.mem_singleton.mp hk
    rw [h]
    exact x.property i (selected_mem I j)
  exact TopCat.ofHom ⟨fun x => ⟨x.val, hi x⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩

/-- On the component indexed by an intersection I, select its j-th divisor
in the inherited order of the original labels. -/
def column (D : SimpleNormalCrossingDivisor X) (q : ℕ) (j : Fin q) :
    multipleIntersectionSpace D q ⟶ multipleIntersectionSpace D 1 :=
  TopCat.ofHom ⟨fun x => ⟨singleton (D := D) (selected x.1 j), componentMap x.1 j x.2⟩, by
    apply continuous_sigma
    intro I
    let J := singleton (D := D) (selected I j)
    have h : Continuous (fun y : intersectionSpace D J.val =>
        (⟨J,y⟩ : multipleIntersectionSpace D 1)) :=
      continuous_sigmaMk (σ := fun K : IntersectionIndex D 1 => (intersectionSpace D K.val : Type)) (i := J)
    exact h.comp (componentMap I j).hom.continuous⟩

theorem column_over_base (D : SimpleNormalCrossingDivisor X) (q : ℕ) (j : Fin q) :
    column D q j ≫ multipleIntersectionMap D 1 = multipleIntersectionMap D q := by
  apply TopCat.hom_ext
  ext x
  cases x
  rfl

abbrev preimage (D : SimpleNormalCrossingDivisor X) (q : ℕ) (U : Opens X.space) :=
  (Opens.map (multipleIntersectionMap D q)).obj U

private def overOpen (D : SimpleNormalCrossingDivisor X) (q : ℕ)
    (U : Opens X.space) (j : Fin q) : C(preimage D q U, preimage D 1 U) := by
  let c := column D q j
  have hm (z : preimage D q U) : c z.val ∈ preimage D 1 U := by
    change multipleIntersectionMap D 1 (c z.val) ∈ U
    have he : multipleIntersectionMap D 1 (c z.val) = multipleIntersectionMap D q z.val :=
      ConcreteCategory.congr_hom (column_over_base D q j) z.val
    rw [he]
    exact z.property
  exact ⟨fun z => ⟨c z.val, hm z⟩,
    Continuous.subtype_mk (c.hom.continuous.comp continuous_subtype_val) _⟩

private def restrictOpen (D : SimpleNormalCrossingDivisor X) (q : ℕ)
    {U V : Opens X.space} (h : V ≤ U) : C(preimage D q V, preimage D q U) :=
  ⟨fun z => ⟨z.val, h z.property⟩, Continuous.subtype_mk continuous_subtype_val _⟩

abbrev sections (D : SimpleNormalCrossingDivisor X) (q : ℕ) :=
  (TopCat.Presheaf.pushforward (ModuleCat ℚ) (multipleIntersectionMap D q)).obj
    (LocallyConstantModuleSheaf.presheaf ℚ (multipleIntersectionSpace D q))

set_option maxHeartbeats 700000 in
/-- Exterior products of functions on the labeled divisors give the determinant
on each labeled multiple intersection, compatibly with open restrictions. -/
def determinant (D : SimpleNormalCrossingDivisor X) (q : ℕ) :
    sections D 1 ⋙ ExteriorPowerStalk.power q ⟶ sections D q where
  app U := ModuleCat.ofHom (IntersectionDeterminant.map (overOpen D q U.unop))
  naturality := by
    intro U V j
    apply ModuleCat.hom_ext
    let h := leOfHom j.unop
    exact (IntersectionDeterminant.map_natural (overOpen D q U.unop) (overOpen D q V.unop)
      (restrictOpen D 1 h) (restrictOpen D q h) (fun _ _ => rfl)).symm

def determinantSection (D : SimpleNormalCrossingDivisor X) (q : ℕ)
    (U : Opens X.space) (v : Fin q → LocallyConstant (preimage D 1 U) ℚ) :
    LocallyConstant (preimage D q U) ℚ :=
  (determinant D q).app (op U) (exteriorPower.ιMulti ℚ q v)

theorem determinant_value (D : SimpleNormalCrossingDivisor X) (q : ℕ)
    (U : Opens X.space) (v : Fin q → LocallyConstant (preimage D 1 U) ℚ) (z : preimage D q U) :
    determinantSection D q U v z =
      (Matrix.of fun i j => v i (⟨column D q j z.val, (overOpen D q U j z).property⟩ :
        preimage D 1 U)).det :=
  IntersectionDeterminant.map_generator (overOpen D q U) v z

#print axioms column_over_base
#print axioms determinant

end CodexAIGC.KoszulIntersectionPresheaf

