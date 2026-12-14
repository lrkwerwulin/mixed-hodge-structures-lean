import CodexAIGCKoszulPhiSheafTerm
import CodexAIGCLogSectionDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulPhiChain
open NativeModuleSheaves NativeSheafCoefficients KoszulPhiSections

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

def target : CochainComplex (ModuleSheaf ℚ X.space) ℕ :=
  ((restrict X.space (algebraMap ℚ ℂ)).mapHomologicalComplex (.up ℕ)).obj (logarithmicDeRhamNat D)

def degreeMap (p q : ℕ) : (koszulModel D p).complex.X q ⟶ (target D).X q := by
  classical
  exact if hq : q ≤ p then ((koszulModel D p).termIso q hq).hom ≫ (termMap D p q).val else 0

theorem degreeMap_pure {p q : ℕ} (hq : q ≤ p) (V : Opens X.space)
    (f : Fin (p-q) → HolomorphicFunction X V) (y : Fin q → DivisorialGroupRationalRaw D V) :
    ((degreeMap D p q).hom.app (op V)).hom
      ((koszulModel D p).toKoszulTerms.pure q hq V f y) =
      ((logSectionUnit D q).app (op V)).hom (koszulPhiValue D p q V f y) := by
  classical
  rw [degreeMap, dif_pos hq]
  let I := (koszulModel D p).termIso q hq
  let z := ((koszulTermUnit D (p-q) q).app (op V)).hom (koszulPureTensor D (p-q) q V f y)
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun g => g.hom) I.inv_hom_id) (op V)) z
  change ((I.hom.hom.app (op V)).hom) ((I.inv.hom.app (op V)).hom z) = z at h
  change (((termMap D p q).val.hom.app (op V)).hom)
    (((I.hom.hom.app (op V)).hom) ((I.inv.hom.app (op V)).hom z)) = _
  rw [h]
  exact (termMap D p q).property V f y

/-- Sheaf maps out of a term of the original model are determined by the original generators. -/
private theorem ext_term {p q : ℕ} (hq : q ≤ p)
    {Y : ModuleSheaf ℚ X.space} {φ ψ : (koszulModel D p).complex.X q ⟶ Y}
    (h : ∀ (V : Opens X.space) f y,
      (φ.hom.app (op V)).hom ((koszulModel D p).toKoszulTerms.pure q hq V f y) =
      (ψ.hom.app (op V)).hom ((koszulModel D p).toKoszulTerms.pure q hq V f y)) : φ = ψ := by
  apply (cancel_epi ((koszulModel D p).termIso q hq).inv).mp
  apply ((sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).homEquiv
    (koszulTermPresheaf D (p-q) q) Y).injective
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext (R := ℚ) (ι := Fin (p-q)) (M := HolomorphicFunction X V.unop)
    (V := DivisorialGroupRationalRaw D V.unop)
  intro f y
  exact h V.unop f y

/-- The two sectional derivative identities for the Koszul comparison. -/
structure GeneratorDifferential (p : ℕ) : Prop where
  step : ∀ (q : ℕ) (hq : q < p) (V : Opens X.space)
    (f : Fin (p-q) → HolomorphicFunction X V) (y : Fin q → DivisorialGroupRationalRaw D V),
    logFormDerivative D V q (koszulPhiValue D p q V f y) =
      ∑ i : Fin (p-q), koszulPhiValue D p (q+1) V
        (fun j => omitFactor (n := p-q) (by omega) f i
          (Fin.cast (by omega : p-(q+1)=(p-q)-1) j))
        (prependFunction (exponentialRationalRaw D V (f i)) y)
  last : ∀ (V : Opens X.space)
    (f : Fin (p-p) → HolomorphicFunction X V) (y : Fin p → DivisorialGroupRationalRaw D V),
    logFormDerivative D V p (koszulPhiValue D p p V f y) = 0

private theorem log_d (q : ℕ) (V : Opens X.space) (a : LogarithmicForm D V q) :
    (((target D).d q (q+1)).hom.app (op V)).hom (((logSectionUnit D q).app (op V)).hom a) =
      ((logSectionUnit D (q+1)).app (op V)).hom (logFormDerivative D V q a) := by
  let R := restrict X.space (algebraMap ℚ ℂ)
  have he : (logarithmicDeRhamNat D).d q (q+1) = logDifferential D q := CochainComplex.of_d _ _ q
  have e : (target D).d q (q+1) = R.map (logDifferential D q) := congrArg R.map he
  rw [e]
  exact logSectionUnit_d D q V a

set_option maxHeartbeats 600000 in
private theorem comm_succ {p : ℕ} (H : GeneratorDifferential D p) (q : ℕ) :
    degreeMap D p q ≫ (target D).d q (q+1) =
      (koszulModel D p).complex.d q (q+1) ≫ degreeMap D p (q+1) := by
  by_cases hq : q ≤ p
  · apply ext_term D hq
    intro V f y
    change (((target D).d q (q+1)).hom.app (op V)).hom
        (((degreeMap D p q).hom.app (op V)).hom ((koszulModel D p).toKoszulTerms.pure q hq V f y)) =
      ((degreeMap D p (q+1)).hom.app (op V)).hom
        ((((koszulModel D p).complex.d q (q+1)).hom.app (op V)).hom
          ((koszulModel D p).toKoszulTerms.pure q hq V f y))
    rw [degreeMap_pure, log_d]
    by_cases ht : q < p
    · rw [(koszulModel D p).differential_formula q ht V f y, H.step q ht V f y, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (degreeMap_pure D (by omega : q+1 ≤ p) V _ _).symm
    · have he : q = p := by omega
      subst q
      have hz : (degreeMap D p (p+1)) = 0 := by
        classical
        rw [degreeMap, dif_neg (by omega : ¬ p+1 ≤ p)]
      rw [hz, H.last V f y, map_zero]
      rfl
  · exact ((koszulModel D p).above q (by omega)).eq_of_src _ _

/-- The sectional identities assemble the unique chain map in the original statement. -/
theorem exists_from_generators (p : ℕ) (H : GeneratorDifferential D p) :
    ∃! u : (koszulModel D p).complex ⟶ target D,
      ∀ (q : ℕ) (hq : q ≤ p) (V : Opens X.space) f y,
        ((u.f q).hom.app (op V)).hom ((koszulModel D p).toKoszulTerms.pure q hq V f y) =
          ((logSectionUnit D q).app (op V)).hom (koszulPhiValue D p q V f y) := by
  let u : (koszulModel D p).complex ⟶ target D :=
    { f := degreeMap D p
      comm' := by
        intro i j hij
        change i + 1 = j at hij
        subst j
        exact comm_succ D H i }
  refine ⟨u, fun _ hq V f y => degreeMap_pure D hq V f y, ?_⟩
  intro v hv
  apply HomologicalComplex.Hom.ext
  funext q
  by_cases hq : q ≤ p
  · apply ext_term D hq
    intro V f y
    exact (hv q hq V f y).trans (degreeMap_pure D hq V f y).symm
  · exact ((koszulModel D p).above q (by omega)).eq_of_src _ _

end CodexAIGC.KoszulPhiChain

#print axioms CodexAIGC.KoszulPhiChain.exists_from_generators