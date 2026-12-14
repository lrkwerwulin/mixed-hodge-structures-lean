import CodexAIGCLogarithmicExteriorDerivative
import CodexAIGCWedgeDeterminant
import CodexAIGCDivisorialDlogCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace Filter
open scoped BigOperators Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.LogarithmicExteriorDerivative

private theorem extDeriv_coefficient {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {q : ℕ} (g : E → ℂ) (a : E → ComplexAlternatingWedge.Alt q E) (z : E)
    (hg : DifferentiableAt ℂ g z) (ha : DifferentiableAt ℂ a z) (v : Fin (q+1) → E) :
    extDeriv (fun w => g w • a w) z v =
      ComplexAlternatingWedge.wedge
        (ContinuousAlternatingMap.ofSubsingleton ℂ E ℂ (0 : Fin 1) (fderiv ℂ g z)) (a z)
        (fun i => v (i.cast (Nat.add_comm 1 q))) + g z * extDeriv a z v := by
  rw [WedgeDeterminant.wedge_one]
  simp only [extDeriv, fderiv_fun_smul hg ha, ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [add_comm]
  congr 1
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, ← Int.cast_smul_eq_zsmul ℂ,
    Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul]
  exact (mul_assoc _ _ _).symm

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
open HolomorphicCoordinateFunctions

theorem coefficient_at {q : ℕ} (f : HolomorphicFunction X V) (a : LogarithmicForm D V q)
    (e : Chart X) (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e) :
    (logCoefficientMultiply D V q f a).val.val e z = value e V f z • a.val.val e z := by
  classical
  have hzV : z ∈ chartDomain X V e := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  rw [value_from_coordinates e V f z hzV]
  change (if h : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e then
    f.val ⟨e.val.symm z, (interior_subset h.2).1⟩ • a.val.val e z else 0) = _
  rw [dif_pos hz]

theorem ordinary_derivative_at (f : HolomorphicFunction X V) (e : Chart X) (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e) :
    (ordinaryToLogSections D V 1 (holomorphicFunctionDerivative X V f)).val.val e z =
      ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates X) ℂ (0 : Fin 1)
        (fderiv ℂ (value e V f) z) := by
  classical
  have hzV : z ∈ chartDomain X V e := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  change (if z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e then
    (holomorphicFunctionDerivative X V f).val e z else 0) = _
  rw [if_pos hz, DivisorialDlogCoordinates.derivative f e z hzV]

/-- Exterior differentiation of a coefficient times a closed logarithmic form. -/
theorem coefficient_closed {q : ℕ} (f : HolomorphicFunction X V) (a : LogarithmicForm D V q)
    (ha : logFormDerivative D V q a = 0) :
    logFormDerivative D V q (logCoefficientMultiply D V q f a) =
      cast (congrArg (LogarithmicForm D V) (Nat.add_comm 1 q))
        (logarithmicWedge D V (ordinaryToLogSections D V 1 (holomorphicFunctionDerivative X V f)) a) := by
  classical
  let L := logFormDerivative D V q (logCoefficientMultiply D V q f a)
  let R := cast (congrArg (LogarithmicForm D V) (Nat.add_comm 1 q))
    (logarithmicWedge D V (ordinaryToLogSections D V 1 (holomorphicFunctionDerivative X V f)) a)
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  change L.val.val e z = R.val.val e z
  by_cases hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e
  · ext v
    have hzV : z ∈ chartDomain X V e := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
    have hEq : (logCoefficientMultiply D V q f a).val.val e =ᶠ[𝓝 z]
        (fun w => value e V f w • a.val.val e w) := by
      filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
      exact coefficient_at D V f a e w hw
    have hd : extDeriv (a.val.val e) z v = 0 := by
      rw [← derivative_at D V a e z hz, ha]
      rfl
    change (logFormDerivative D V q (logCoefficientMultiply D V q f a)).val.val e z v =
      (cast (congrArg (LogarithmicForm D V) (Nat.add_comm 1 q))
        (logarithmicWedge D V (ordinaryToLogSections D V 1 (holomorphicFunctionDerivative X V f)) a)).val.val e z v
    rw [derivative_at D V _ e z hz, hEq.extDeriv_eq,
      extDeriv_coefficient _ _ z (value_analytic e V f z hzV).differentiableAt
        (a.val.property.2 e z hz).differentiableAt v,
      hd, mul_zero, add_zero, cast_apply D V (Nat.add_comm 1 q),
      LogarithmicWedgeMap.coordinate, ordinary_derivative_at D V f e z hz]
    rfl
  · rw [L.val.property.1.1 e z hz, R.val.property.1.1 e z hz]

end CodexAIGC.LogarithmicExteriorDerivative

#print axioms CodexAIGC.LogarithmicExteriorDerivative.coefficient_closed