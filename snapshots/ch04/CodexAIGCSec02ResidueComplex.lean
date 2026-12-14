import CodexAIGCCochainMapFromDegree
import CodexAIGCSec02ResidueSheafMap
import CodexAIGCSec02ResidueComplexCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.Sec02ResidueComplex

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
open Sec02ResidueSheafMap

open Sec02ResidueComplexCoordinates

variable {X : AnalyticManifold}
  (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

private def component (R : SectionFamily D I) (hr : RestrictionLaw D I R) (q : ℕ) :
    (logarithmicDeRham D).X ((I.card + q : ℕ) : ℤ) ⟶
      (target D I).X ((I.card + q : ℕ) : ℤ) :=
  (logarithmicTermIso D (I.card + q)).hom ≫ sheafMap D I R hr q ≫
    (targetTermIso D I q).inv

private theorem component_comm (R : SectionFamily D I)
    (hr : RestrictionLaw D I R) (hd : DifferentialLaw D I R) (q : ℕ) :
    (logarithmicDeRham D).d ((I.card + q : ℕ) : ℤ) ((I.card + q + 1 : ℕ) : ℤ) ≫
      component D I R hr (q + 1) =
        component D I R hr q ≫ (target D I).d ((I.card + q : ℕ) : ℤ) ((I.card + q + 1 : ℕ) : ℤ) := by
  rw [log_d_eq, target_d_eq]
  have hcancel : (logarithmicTermIso D (I.card + q + 1)).inv ≫
      (logarithmicTermIso D (I.card + (q + 1))).hom ≫
        sheafMap D I R hr (q + 1) ≫ (targetTermIso D I (q + 1)).inv =
      sheafMap D I R hr (q + 1) ≫ (targetTermIso D I (q + 1)).inv := by
    exact Iso.inv_hom_id_assoc (logarithmicTermIso D (I.card + (q + 1))) _
  simp only [component, Category.assoc, Linear.comp_units_smul, hcancel, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp] using
    congrArg (fun t => (logarithmicTermIso D (I.card + q)).hom ≫ t ≫
      (targetTermIso D I (q + 1)).inv) (differential D I R hr hd q)

def BoundaryLaw (R : SectionFamily D I) : Prop :=
  ∀ (p : ℕ) (h : p + 1 = I.card) (V : Opens X.space) (a : LogarithmicForm D V p),
    R 0 V (cast (congrArg (LogarithmicForm D V) h) (logFormDerivative D V p a)) = 0

private theorem component_boundary (R : SectionFamily D I)
    (hr : RestrictionLaw D I R) (hz : BoundaryLaw D I R) :
    (logarithmicDeRham D).d ((I.card : ℤ) - 1) (I.card : ℤ) ≫ component D I R hr 0 = 0 := by
  by_cases hn : 0 < I.card
  · let p := I.card - 1
    have hp : p + 1 = I.card := by dsimp [p]; omega
    have hi : ComplexShape.embeddingUpNat.f p = (I.card : ℤ) - 1 := by change (p : ℤ) = _; omega
    change (logarithmicDeRham D).d ((I.card : ℤ) - 1) (I.card : ℤ) ≫
      (logarithmicTermIso D I.card).hom ≫ sheafMap D I R hr 0 ≫
        (targetTermIso D I 0).inv = 0
    rw [← Category.assoc, source_boundary D hp hi]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom _), ← Category.assoc (logDifferential D p),
      boundary D I R hr hp (hz p hp), zero_comp, comp_zero]
  · have hzero : IsZero ((logarithmicDeRham D).X ((I.card : ℤ) - 1)) :=
      (logarithmicDeRhamNat D).isZero_extend_X ComplexShape.embeddingUpNat _ (by
        intro k hk
        change (k : ℤ) = (I.card : ℤ) - 1 at hk
        omega)
    exact hzero.eq_of_src _ _

/-- The residue on sections gives the actual chain map into the shifted
direct image once its section equations are established. -/
def map (R : SectionFamily D I) (hr : RestrictionLaw D I R)
    (hd : DifferentialLaw D I R) (hz : BoundaryLaw D I R) :
    logarithmicDeRham D ⟶ target D I :=
  CochainMapFromDegree.map (component D I R hr)
    (component_comm D I R hr hd) (component_boundary D I R hr hz)

theorem map_apply (R : SectionFamily D I) (hr : RestrictionLaw D I R)
    (hd : DifferentialLaw D I R) (hz : BoundaryLaw D I R)
    (q : ℕ) (V : Opens X.space) (a : LogarithmicForm D V (I.card + q)) :
    ((((logarithmicTermIso D (I.card + q)).inv ≫ (map D I R hr hd hz).f ((I.card + q : ℕ) : ℤ) ≫
       (targetTermIso D I q).hom).hom.app (op V)).hom)
      (((sectionUnit D (I.card + q)).app (op V)).hom a) =
    ((sectionUnit (E D I) q).app (op (stratumOpen D I V))).hom (R q V a) := by
  have h : (logarithmicTermIso D (I.card + q)).inv ≫
      (map D I R hr hd hz).f ((I.card + q : ℕ) : ℤ) ≫ (targetTermIso D I q).hom =
        sheafMap D I R hr q := by
    rw [map, CochainMapFromDegree.map_f _ _ _ q]
    simp only [component, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  exact sheafMap_apply D I R hr q V a

#print axioms map
#print axioms map_apply

end CodexAIGC.Sec02ResidueComplex

