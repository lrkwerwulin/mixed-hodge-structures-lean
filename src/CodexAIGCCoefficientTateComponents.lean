import CodexAIGCCoefficientTateFiltration
import CodexAIGCCoefficientNativeTensorComponents
import CodexAIGCCoefficientHodgeNumbers

/-! Actual Tate tensor components and their shifted Hodge numbers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge

namespace TateComplexLattice
variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]

omit [IsScalarTower R ℝ ℂ] in
theorem realPure_component (r p q : ℤ) :
    (realPure R r).component p q =
      if (p,q) = (-r,-r) then ⊤ else ⊥ := by
  by_cases hd : (p,q) = (-r,-r)
  · have hp : p = -r := congrArg Prod.fst hd
    have hq : q = -r := congrArg Prod.snd hd
    subst p
    subst q
    have hw : (-r) + (-r) = -2*r := by omega
    simp [RealPureHodgeStructure.component, hw, realPure, DecreasingFiltration.concentrated]
  · by_cases hw : p+q = -2*r
    · by_cases hp : p ≤ -r
      · have hq : ¬q ≤ -r := by
          intro hq
          apply hd
          apply Prod.ext <;> omega
        simp [RealPureHodgeStructure.component, hw, realPure,
          DecreasingFiltration.concentrated, hp, hq, hd]
      · simp [RealPureHodgeStructure.component, hw, realPure,
          DecreasingFiltration.concentrated, hp, hd]
    · rw [RealPureHodgeStructure.component_off_weight _ _ _ hw]
      simp only [if_neg hd]

theorem hodge_component (r : ℤ) (d : ℤ × ℤ) :
    (hodge R r).component d = if d = (-r,-r) then ⊤ else ⊥ := by
  change ((realPure R r).component d.1 d.2).comap
    CoefficientRealification.complexEquiv.symm.toLinearMap = _
  rw [realPure_component]
  by_cases hd : d = (-r,-r)
  · simp only [hd, if_true, Submodule.comap_top]
  · simp only [Prod.eta, hd, if_false, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr CoefficientRealification.complexEquiv.symm.injective

end TateComplexLattice

section ConcentratedTensorComponent
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem tensor_concentrated_component_map_rid (A : ℤ × ℤ → Submodule K M)
    (r : ℤ) (d : ℤ × ℤ) :
    (⨆ i : RealHodgeStructure.TensorIndex, ⨆ (_ : RealHodgeStructure.tensorDegree i = d),
      tensorSubspace (A i.1) (if i.2 = (-r,-r) then (⊤ : Submodule K K) else ⊥)).map
        (TensorProduct.rid K M).toLinearMap = A (d.1+r,d.2+r) := by
  simp only [Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    by_cases hj : i.2 = (-r,-r)
    · rw [if_pos hj, tensorSubspace_map_rid]
      have he : i.1 = (d.1+r,d.2+r) := by
        have h1 := congrArg Prod.fst hi
        have h2 := congrArg Prod.snd hi
        have hj1 := congrArg Prod.fst hj
        have hj2 := congrArg Prod.snd hj
        dsimp [RealHodgeStructure.tensorDegree] at h1 h2
        apply Prod.ext <;> omega
      rw [he]
    · simp only [if_neg hj, tensorSubspace_bot_right, Submodule.map_bot, bot_le]
  · let i : RealHodgeStructure.TensorIndex := ((d.1+r,d.2+r),(-r,-r))
    have hi : RealHodgeStructure.tensorDegree i = d := by
      apply Prod.ext <;> dsimp [i, RealHodgeStructure.tensorDegree] <;> omega
    apply le_iSup_of_le i
    apply le_iSup_of_le hi
    simp only [i, if_true, tensorSubspace_map_rid, le_refl]

end ConcentratedTensorComponent

namespace CoefficientHodgeStructure
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

theorem hodgeNumber_eq_finrank_native (H : CoefficientHodgeStructure R V) (p q : ℤ) :
    H.hodgeNumber p q = Module.finrank ℂ (H.component (p,q)) := by
  let e := CoefficientRealification.complexEquiv (R := R) (V := V)
  have he : H.component (p,q) = (H.realHodge.component (p,q)).map e.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  change Module.finrank ℂ (H.realHodge.component (p,q)) = _
  rw [he]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective
    (H.realHodge.component (p,q))).finrank_eq

end CoefficientHodgeStructure

namespace CoefficientTate
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

/-- The actual tensor twist has shifted components, including in the full multiweight convention. -/
theorem twist_component (H : CoefficientHodgeStructure R V) (r : ℤ)
    (d : ℤ × ℤ) (hR : Function.Injective (algebraMap R ℂ)) :
    ((twist H r).component d).map (complexEquiv r hR).toLinearMap = H.component (d.1+r,d.2+r) := by
  change ((H.tensor (TateComplexLattice.hodge R r)).component d).map _ = _
  rw [CoefficientTensor.native_component, ← Submodule.map_comp,
    complexEquiv_comp_tensorSymm, Submodule.map_comp]
  simp only [Submodule.map_iSup, tensorSubspace_map_eq, Submodule.map_id,
    TateComplexLattice.hodge_component]
  have ht : ∀ i : ℤ × ℤ, ((if i = (-r,-r) then
      (⊤ : Submodule ℂ (ℂ ⊗[R] TateComplexLattice.Carrier R r)) else ⊥)).map
        (coefficientComplexEquiv r hR).toLinearMap =
          (if i = (-r,-r) then (⊤ : Submodule ℂ ℂ) else ⊥) := by
    intro i
    by_cases hi : i = (-r,-r)
    · simp only [hi, if_true, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (coefficientComplexEquiv r hR).surjective
    · simp only [hi, if_false, Submodule.map_bot]
  simp only [ht]
  simpa only [Submodule.map_iSup] using tensor_concentrated_component_map_rid H.component r d

theorem twist_hodgeNumber (H : CoefficientHodgeStructure R V) (r p q : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) :
    (twist H r).hodgeNumber p q = H.hodgeNumber (p+r) (q+r) := by
  rw [CoefficientHodgeStructure.hodgeNumber_eq_finrank_native,
    CoefficientHodgeStructure.hodgeNumber_eq_finrank_native]
  have he := (Submodule.equivMapOfInjective (complexEquiv (V := V) r hR).toLinearMap
    (complexEquiv r hR).injective ((twist H r).component (p,q))).finrank_eq
  rw [twist_component] at he
  exact he

/-- Equation II-6 on the full original-coefficient Tate tensor object. -/
theorem twist_hodgePolynomial (H : CoefficientHodgeStructure R V) (r : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) :
    (twist H r).hodgePolynomial =
      H.hodgePolynomial * AddMonoidAlgebra.single (-r,-r) 1 := by
  ext d
  obtain ⟨p,q⟩ := d
  rw [AddMonoidAlgebra.mul_single_apply, mul_one]
  have hd : (p,q) + -(-r,-r) = (p+r,q+r) := by
    apply Prod.ext <;> simp
  rw [hd, CoefficientHodgeStructure.hodgePolynomial_apply,
    CoefficientHodgeStructure.hodgePolynomial_apply, twist_hodgeNumber H r p q hR]

end CoefficientTate
end CodexAIGC.MixedHodge
