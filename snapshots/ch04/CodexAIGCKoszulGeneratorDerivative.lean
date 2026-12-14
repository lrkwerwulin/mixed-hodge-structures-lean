import CodexAIGCLogarithmicWedgeClosed
import CodexAIGCLogarithmicCoefficientDerivative
import CodexAIGCHolomorphicProductDerivative
import CodexAIGCKoszulDlogExponential
import CodexAIGCKoszulPhiChain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace
open scoped BigOperators
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulPhiChain

open LogarithmicExteriorDerivative HolomorphicCoordinateFunctions HolomorphicProductDerivative

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
variable (V : Opens X.space)

private def evaluate {n : ℕ} (e : Chart X) (z : Coordinates X) (v : Fin n → Coordinates X) :
    LogarithmicForm D V n →ₗ[ℂ] ℂ where
  toFun a := a.val.val e z v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem eq_of_evaluate {n : ℕ} {a b : LogarithmicForm D V n}
    (h : ∀ (e : Chart X) (z : Coordinates X),
      z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e →
      ∀ v, evaluate D V e z v a = evaluate D V e z v b) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  ext v
  by_cases hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e
  · exact h e z hz v
  · rw [a.val.property.1.1 e z hz, b.val.property.1.1 e z hz]

private theorem coefficient_one {n : ℕ} (a : LogarithmicForm D V n) :
    logCoefficientMultiply D V n 1 a = a := by
  apply eq_of_evaluate D V
  intro e z hz v
  have hzV : z ∈ chartDomain X V e := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  change (logCoefficientMultiply D V n 1 a).val.val e z v = a.val.val e z v
  rw [coefficient_at D V _ _ e z hz, value_from_coordinates e V 1 z hzV]
  change ((1 : ℂ) • a.val.val e z) v = a.val.val e z v
  rw [one_smul]

private theorem period_step (q : ℕ) :
    (TateComplexLattice.periodBase ^ ((q+1 : ℕ) : ℤ))⁻¹ * TateComplexLattice.periodBase =
      (TateComplexLattice.periodBase ^ (q : ℤ))⁻¹ := by
  let k := TateComplexLattice.periodBase
  have hk : k ≠ 0 := TateComplexLattice.periodBase_ne_zero
  change (k ^ ((q+1 : ℕ) : ℤ))⁻¹ * k = (k ^ (q : ℤ))⁻¹
  rw [Nat.cast_succ, zpow_add₀ hk, zpow_one]
  field_simp [hk, zpow_ne_zero (q : ℤ) hk]

private theorem prepend_eq {A : Type} {q : ℕ} (x : A) (y : Fin q → A) :
    prependFunction x y = Fin.cons x y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [prependFunction]

set_option maxHeartbeats 950000 in
private theorem derivative_step (p q : ℕ) (hq : q < p)
    (f : Fin (p-q) → HolomorphicFunction X V) (y : Fin q → DivisorialGroupRationalRaw D V) :
    logFormDerivative D V q (koszulPhiValue D p q V f y) =
      ∑ i : Fin (p-q), koszulPhiValue D p (q+1) V
        (fun j => omitFactor (n := p-q) (by omega) f i
          (Fin.cast (by omega : p-(q+1)=(p-q)-1) j))
        (prependFunction (exponentialRationalRaw D V (f i)) y) := by
  classical
  let k := TateComplexLattice.periodBase
  let c := (k ^ (q : ℤ))⁻¹
  let a := logarithmicWedgeMany D V q (fun j => dlogRationalRaw D V (y j))
  have hc : logFormDerivative D V q a = 0 :=
    many_closed D V q _ (fun j => KoszulDlog.closed D V (y j))
  let remainingFactors (i : Fin (p-q)) (j : Fin (p-(q+1))) :=
    omitFactor (n := p-q) (by omega) f i (Fin.cast (by omega : p-(q+1)=(p-q)-1) j)
  change logFormDerivative D V q (koszulPhiValue D p q V f y) =
    ∑ i, koszulPhiValue D p (q+1) V (remainingFactors i)
      (prependFunction (exponentialRationalRaw D V (f i)) y)
  apply eq_of_evaluate D V
  intro e z hz v
  have hzV : z ∈ chartDomain X V e := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  let ev := evaluate D V e z v
  let L : (Coordinates X →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    ((AlternatingCoordinateAnalytic.evaluation (v ∘ Fin.cast (Nat.add_comm 1 q))).toLinearMap.comp
      ((ComplexAlternatingWedge.bilinear 1 q).flip (a.val.val e z))).comp
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℂ) (E := Coordinates X) (F := ℂ) (0 : Fin 1)).toLinearEquiv.toLinearMap
  have ev_succ (i : Fin (p-q)) :
      ev (koszulPhiValue D p (q+1) V (remainingFactors i)
          (prependFunction (exponentialRationalRaw D V (f i)) y)) =
        c * (value e V (∏ j ∈ Finset.univ.erase i, f j) z * L (fderiv ℂ (value e V (f i)) z)) := by
    have hp : (∏ j, remainingFactors i j) = ∏ j ∈ Finset.univ.erase i, f j := by
      exact (Equiv.prod_comp (finCongr (by omega : p-(q+1)=(p-q)-1)) _).trans
        (product_omit (by omega) f i)
    have he : (fun j => dlogRationalRaw D V (prependFunction (exponentialRationalRaw D V (f i)) y j)) =
        Fin.cons (k • ordinaryToLogSections D V 1 (holomorphicFunctionDerivative X V (f i)))
          (fun j => dlogRationalRaw D V (y j)) := by
      rw [prepend_eq]
      funext j
      refine Fin.cases ?_ (fun _ => rfl) j
      exact KoszulDlog.exponential D V (f i)
    unfold koszulPhiValue
    rw [ev.map_smul, hp, he, many_succ D V]
    change (TateComplexLattice.periodBase ^ ((q+1 : ℕ) : ℤ))⁻¹ *
        (logCoefficientMultiply D V (q+1) (∏ j ∈ Finset.univ.erase i, f j)
          (cast (congrArg (LogarithmicForm D V) (Nat.add_comm 1 q))
            (logarithmicWedge D V (k • ordinaryToLogSections D V 1
              (holomorphicFunctionDerivative X V (f i))) a))).val.val e z v = _
    rw [coefficient_at D V _ _ e z hz, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      cast_apply D V (Nat.add_comm 1 q), LogarithmicWedgeMap.coordinate]
    change (TateComplexLattice.periodBase ^ ((q+1 : ℕ) : ℤ))⁻¹ *
      (value e V (∏ j ∈ Finset.univ.erase i, f j) z *
        ComplexAlternatingWedge.wedge (k • (ordinaryToLogSections D V 1
          (holomorphicFunctionDerivative X V (f i))).val.val e z) (a.val.val e z)
          (v ∘ Fin.cast (Nat.add_comm 1 q))) = _
    rw [ComplexAlternatingWedge.wedge_smul_left, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, ordinary_derivative_at D V _ e z hz]
    change (TateComplexLattice.periodBase ^ ((q+1 : ℕ) : ℤ))⁻¹ *
      (value e V (∏ j ∈ Finset.univ.erase i, f j) z * (TateComplexLattice.periodBase *
        L (fderiv ℂ (value e V (f i)) z))) = _
    rw [mul_left_comm (value e V (∏ j ∈ Finset.univ.erase i, f j) z), ← mul_assoc, period_step]
  change ev (logFormDerivative D V q (koszulPhiValue D p q V f y)) = ev _
  calc
    _ = c * L (fderiv ℂ (value e V (∏ i, f i)) z) := by
      unfold koszulPhiValue
      rw [map_smul, coefficient_closed D V (∏ i, f i) a hc, ev.map_smul]
      change c * (cast (congrArg (LogarithmicForm D V) (Nat.add_comm 1 q))
        (logarithmicWedge D V (ordinaryToLogSections D V 1
          (holomorphicFunctionDerivative X V (∏ i, f i))) a)).val.val e z v = _
      rw [cast_apply D V (Nat.add_comm 1 q), LogarithmicWedgeMap.coordinate,
        ordinary_derivative_at D V _ e z hz]
      rfl
    _ = ∑ i, c * (value e V (∏ j ∈ Finset.univ.erase i, f j) z *
        L (fderiv ℂ (value e V (f i)) z)) := by
      rw [fderiv_prod Finset.univ f e z hzV, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul]
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => (ev_succ i).symm)

private theorem derivative_last (p : ℕ) (f : Fin (p-p) → HolomorphicFunction X V)
    (y : Fin p → DivisorialGroupRationalRaw D V) :
    logFormDerivative D V p (koszulPhiValue D p p V f y) = 0 := by
  haveI : IsEmpty (Fin (p-p)) := by rw [Nat.sub_self]; infer_instance
  have h : ∏ i, f i = 1 := Finset.prod_of_isEmpty _
  unfold koszulPhiValue
  rw [h, coefficient_one D V, map_smul, many_closed D V _ _ (fun i => KoszulDlog.closed D V (y i)),
    smul_zero]

/-- The analytic generator computation for the original normalized Koszul map. -/
theorem generatorDifferential (p : ℕ) : GeneratorDifferential D p where
  step q hq V f y := derivative_step D V p q hq f y
  last V f y := derivative_last D V p f y

theorem exists_comparison (p : ℕ) :
    ∃! u : (koszulModel D p).complex ⟶ target D,
      ∀ (q : ℕ) (hq : q ≤ p) (V : Opens X.space) f y,
        ((u.f q).hom.app (Opposite.op V)).hom ((koszulModel D p).toKoszulTerms.pure q hq V f y) =
          ((logSectionUnit D q).app (Opposite.op V)).hom (koszulPhiValue D p q V f y) :=
  exists_from_generators D p (generatorDifferential D p)

end CodexAIGC.KoszulPhiChain

#print axioms CodexAIGC.KoszulPhiChain.exists_comparison