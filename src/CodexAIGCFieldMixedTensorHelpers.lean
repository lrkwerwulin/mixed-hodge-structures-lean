import CodexAIGCFieldMixedTransport
import CodexAIGCMixedTensor
noncomputable section
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge.FieldTensor
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
section Complexification
variable {V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

/-- The actual complexification of the rational tensor product. -/
def tensorComplexificationEquiv :
    Carrier (K:=K) (V ⊗[K] U) ≃ₗ[ℂ] Carrier (K:=K) V ⊗[ℂ] Carrier (K:=K) U :=
  TensorProduct.AlgebraTensorModule.distribBaseChange K ℂ V U

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem tensorComplexificationEquiv_tmul (z : ℂ) (v : V) (u : U) :
    tensorComplexificationEquiv (z ⊗ₜ[K] (v ⊗ₜ[K] u)) =
      (z ⊗ₜ[K] v) ⊗ₜ[ℂ] (1 ⊗ₜ[K] u) := rfl

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem tensorComplexificationEquiv_symm_tmul (z w : ℂ) (v : V) (u : U) :
    tensorComplexificationEquiv.symm ((z ⊗ₜ[K] v) ⊗ₜ[ℂ] (w ⊗ₜ[K] u)) =
      (z * w) ⊗ₜ[K] (v ⊗ₜ[K] u) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul K ℂ v u z w

/-- The tensor product of the two canonical conjugations is conjugate-semilinear. -/
def tensorConjugation : Carrier (K:=K) V ⊗[ℂ] Carrier (K:=K) U ≃ₛₗ[starRingEnd ℂ]
    Carrier (K:=K) V ⊗[ℂ] Carrier (K:=K) U := TensorProduct.congr conj conj

@[simp] theorem tensorConjugation_tmul (x : Carrier (K:=K) V) (y : Carrier (K:=K) U) :
    tensorConjugation (x ⊗ₜ[ℂ] y) = conj x ⊗ₜ[ℂ] conj y := rfl

/-- The scalar-extension comparison respects the actual rational conjugation. -/
theorem tensorComplexificationEquiv_conjugation (x : Carrier (K:=K) (V ⊗[K] U)) :
    tensorComplexificationEquiv (conj x) = tensorConjugation (tensorComplexificationEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v u => simp
    | add t s ht hs => simp only [TensorProduct.tmul_add, map_add, ht, hs]
  | add x y hx hy => simp only [map_add, hx, hy]

end Complexification
end CodexAIGC.MixedHodge.FieldTensor
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V]
namespace IncreasingFiltration
/-- The genuine quotient projection from the ambient complex weight subspace. -/
def fieldExtensionProjection (W : IncreasingFiltration K V) (n : ℤ) :
    W.fieldComplexify.step n →ₗ[ℂ] Carrier (K:=K) (W.Graded n) :=
  (FieldAmbientGraded.ambientGradedComparison (W.step n) (W.step (n - 1))
    (W.predecessor_le n)).toLinearMap.comp
      (gradedClass (W.fieldComplexify.step n) (W.fieldComplexify.step (n - 1)))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem fieldExtensionProjection_baseChange (W : IncreasingFiltration K V) (n : ℤ)
    (x : Carrier (K:=K) (W.step n)) :
    W.fieldExtensionProjection n (Submodule.toBaseChange.toLinearEquiv ℂ (W.step n) x) =
      FieldAmbientGraded.complexGradedProjection (W.step n) (W.step (n - 1)) x :=
  FieldAmbientGraded.ambientGradedComparison_class _ _ (W.predecessor_le n) x

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem fieldExtensionProjection_eq_zero (W : IncreasingFiltration K V) (n : ℤ)
    (x : W.fieldComplexify.step n) :
    W.fieldExtensionProjection n x = 0 ↔ (x : Carrier (K:=K) V) ∈ W.fieldComplexify.step (n - 1) := by
  change FieldAmbientGraded.ambientGradedComparison _ _ (W.predecessor_le n) (gradedClass _ _ x) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero _


omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem mem_field_extension_graded_hodge_iff (W : IncreasingFiltration K V) (F : DecreasingFiltration ℂ (Carrier (K:=K) V)) (n p : ℤ)
    (z : Carrier (K:=K) (W.Graded n)) :
    z ∈ (inducedFieldGradedHodge W F n).step p ↔
      ∃ x : W.fieldComplexify.step n,
        (x : Carrier (K:=K) V) ∈ F.step p ∧ W.fieldExtensionProjection n x = z := by
  have hstep : (inducedFieldGradedHodge W F n).step p =
      ((F.step p).comap ((W.step n).subtype.baseChange ℂ)).map
        (FieldAmbientGraded.complexGradedProjection (W.step n) (W.step (n-1))) := by
    rw [FieldAmbientGraded.complexGradedProjection_eq_baseChange]
    rfl
  rw [hstep]
  change z ∈ ((F.step p).comap ((W.step n).subtype.baseChange ℂ)).map
    (FieldAmbientGraded.complexGradedProjection (W.step n) (W.step (n - 1))) ↔
      ∃ x : (W.step n).baseChange ℂ,
        (x : Carrier (K:=K) V) ∈ F.step p ∧ W.fieldExtensionProjection n x = z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Submodule.toBaseChange.toLinearEquiv ℂ (W.step n) y, hy, ?_⟩
    exact W.fieldExtensionProjection_baseChange n y
  · rintro ⟨x, hx, rfl⟩
    let e := Submodule.toBaseChange.toLinearEquiv ℂ (W.step n)
    refine ⟨e.symm x, ?_, ?_⟩
    · change ((e (e.symm x) : (W.step n).baseChange ℂ) : Carrier (K:=K) V) ∈ F.step p
      simpa using hx
    · rw [← W.fieldExtensionProjection_baseChange n (e.symm x)]
      exact congrArg (fun y : (W.step n).baseChange ℂ => W.fieldExtensionProjection n y)
        (e.apply_symm_apply x)



end IncreasingFiltration
end CodexAIGC.MixedHodge