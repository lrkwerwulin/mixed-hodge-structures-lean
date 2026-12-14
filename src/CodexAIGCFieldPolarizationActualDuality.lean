import CodexAIGCFieldPureHodgeEquivalences
import CodexAIGCFieldPureCoefficientBridge
import CodexAIGCCoefficientTateFiltration

/-! The field correction of 2.11 on the actual tensor with the embedded
Tate coefficient module, together with its genuine native Hodge filtration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldPolarization
open FieldComplexification
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}
  {H : FieldPureHodgeStructure K V k}

def normalizedDualityHodgeEquiv (P : FieldPolarization H) :
    FieldPureHodgeEquiv H (dualityTarget H) :=
  ⟨P.dualityEquiv,P.dualityMorphism.preserves⟩

def actualDualityTarget (H : FieldPureHodgeStructure K V k) :
    FieldPureHodgeStructure K
      (Module.Dual K V ⊗[K] TateComplexLattice.Carrier K (-k)) k :=
  (dualityTarget H).transport
    (CoefficientTate.basisEquiv (-k) (RingHom.injective (algebraMap K ℂ)))

theorem actualDualityTarget_hodge_step (H : FieldPureHodgeStructure K V k) (p : ℤ) :
    (actualDualityTarget H).hodge.step p =
      (CoefficientTate.twist H.dual.toCoefficient (-k)).hodge.step p := by
  let e := CoefficientTate.basisEquiv (V := Module.Dual K V) (-k)
    (RingHom.injective (algebraMap K ℂ))
  have hi : Function.Injective (e.toLinearMap.baseChange ℂ) :=
    (e.baseChange K ℂ _ _).injective
  apply Submodule.map_injective_of_injective hi
  have h := CoefficientTate.twist_hodge_step_baseChange H.dual.toCoefficient (-k) p
    (RingHom.injective (algebraMap K ℂ))
  rw [FieldPureHodgeStructure.toCoefficient_hodge_step] at h
  rw [actualDualityTarget,FieldPureHodgeStructure.transport_hodge_step]
  have hh : (dualityTarget H).hodge.step p = H.dual.hodge.step (p + -k) := by
    simp only [dualityTarget,FieldPureHodgeStructure.reweight_hodge_step]
    rfl
  rw [hh]
  change ((H.dual.hodge.step (p + -k)).comap (e.toLinearMap.baseChange ℂ)).map
      (e.toLinearMap.baseChange ℂ) = _
  have hs : Function.Surjective (e.toLinearMap.baseChange ℂ) :=
    (e.baseChange K ℂ _ _).surjective
  rw [Submodule.map_comap_eq_of_surjective hs]
  exact h.symm

def actualDualityHodgeEquiv (P : FieldPolarization H) :
    FieldPureHodgeEquiv H (actualDualityTarget H) where
  linearEquiv := P.dualityEquiv.trans
    (CoefficientTate.basisEquiv (-k) (RingHom.injective (algebraMap K ℂ))).symm
  preserves := by
    intro p y hy
    obtain ⟨x,hx,rfl⟩ := hy
    change (CoefficientTate.basisEquiv (-k) (RingHom.injective (algebraMap K ℂ))).toLinearMap.baseChange ℂ
      (((P.dualityEquiv.trans
        (CoefficientTate.basisEquiv (-k) (RingHom.injective (algebraMap K ℂ))).symm).toLinearMap.baseChange ℂ) x)
      ∈ (dualityTarget H).hodge.step p
    have he : (CoefficientTate.basisEquiv (-k) (RingHom.injective (algebraMap K ℂ))).toLinearMap.comp
        (P.dualityEquiv.trans
          (CoefficientTate.basisEquiv (-k) (RingHom.injective (algebraMap K ℂ))).symm).toLinearMap =
        P.form := by
      apply LinearMap.ext
      intro v
      exact (CoefficientTate.basisEquiv (V := Module.Dual K V) (-k)
        (RingHom.injective (algebraMap K ℂ))).apply_symm_apply (P.dualityEquiv v)
    change (((CoefficientTate.basisEquiv (-k) (RingHom.injective (algebraMap K ℂ))).toLinearMap.baseChange ℂ).comp
      ((P.dualityEquiv.trans
        (CoefficientTate.basisEquiv (-k) (RingHom.injective (algebraMap K ℂ))).symm).toLinearMap.baseChange ℂ)) x
      ∈ (dualityTarget H).hodge.step p
    rw [← LinearMap.baseChange_comp,he]
    exact P.dualityMorphism.preserves_step p hx

@[simp] theorem actualDualityHodgeEquiv_normalized (P : FieldPolarization H) (v : V) :
    CoefficientTate.basisEquiv (-k) (RingHom.injective (algebraMap K ℂ))
      (P.actualDualityHodgeEquiv.linearEquiv v) = P.form v :=
  LinearEquiv.apply_symm_apply _ _

end CodexAIGC.MixedHodge.FieldPolarization
