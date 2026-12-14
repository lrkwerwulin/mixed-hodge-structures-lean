import CodexAIGCFieldPolarizationTensorForm
import CodexAIGCPureTensor
import CodexAIGCFieldPureTensorFiltration
import CodexAIGCFieldPolarizationTensorComparison
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldPolarization
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
theorem tensorForm_zero_of_orthogonal (Q : LinearMap.BilinForm K V) (Q' : LinearMap.BilinForm K U)
    (A B : Submodule K V) (C D : Submodule K U)
    (h : (∀ x∈A, ∀ y∈B, Q x y=0) ∨ (∀ x∈C, ∀ y∈D, Q' x y=0))
    (x : V ⊗[K] U) (hx : x∈tensorSubspace A C)
    (y : V ⊗[K] U) (hy : y∈tensorSubspace B D) : tensorForm Q Q' x y=0 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x z =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul y w =>
      change tensorForm Q Q' ((x:V) ⊗ₜ[K] (z:U)) ((y:V) ⊗ₜ[K] (w:U)) = 0
      rw [tensorForm_tmul]
      rcases h with h|h
      · simp only [h x x.property y y.property,zero_mul]
      · simp only [h z z.property w w.property,mul_zero]
    | add y w hy hw => simp only [map_add,hy,hw,add_zero]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz,add_zero]

section Polarized
open FieldComplexification
variable [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [FiniteDimensional K V] [FiniteDimensional K U] {k l : ℤ}
  {H : FieldPureHodgeStructure K V k} {G : FieldPureHodgeStructure K U l}
theorem tensorForm_hodge_orthogonal_le (P : FieldPolarization H) (Q : FieldPolarization G) (p : ℤ) :
    (H.tensor G).hodge.step (k+l-p+1) ≤
      ((H.tensor G).hodge.step p).orthogonalBilin ((tensorForm P.form Q.form).baseChange ℂ) := by
  intro y hy x hx
  change (tensorForm P.form Q.form).baseChange ℂ x y = 0
  rw [H.tensor_hodge_step G p] at hx
  rw [H.tensor_hodge_step G (k+l-p+1)] at hy
  refine Submodule.iSup_induction _ (motive := fun x => (tensorForm P.form Q.form).baseChange ℂ x y = 0) hx (fun a x hx => ?_) (by simp) ?_
  · obtain ⟨x,hx,rfl⟩ := hx
    refine Submodule.iSup_induction _ (motive := fun y => (tensorForm P.form Q.form).baseChange ℂ (FieldTensor.tensorComplexificationEquiv.symm x) y = 0) hy (fun b y hy => ?_) (by simp) ?_
    · obtain ⟨y,hy,rfl⟩ := hy
      rw [tensorForm_baseChange]
      simp only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
      apply tensorForm_zero_of_orthogonal (P.form.baseChange ℂ) (Q.form.baseChange ℂ)
        (H.hodge.step a) (H.hodge.step b) (G.hodge.step (p-a))
        (G.hodge.step (k+l-p+1-b)) _ x hx y hy
      by_cases hab : k-a+1 ≤ b
      · left
        intro v hv w hw
        have ho : w ∈ (H.hodge.step a).orthogonalBilin (P.form.baseChange ℂ) := by
          rw [P.hodge_orthogonal]
          exact H.hodge.antitone hab hw
        exact ho v hv
      · right
        intro v hv w hw
        have ho : w ∈ (G.hodge.step (p-a)).orthogonalBilin (Q.form.baseChange ℂ) := by
          rw [Q.hodge_orthogonal]
          exact G.hodge.antitone (by omega) hw
        exact ho v hv
    · intro y z hy hz
      simp only [map_add,hy,hz,add_zero]
  · intro x z hx hz
    simp only [map_add,LinearMap.add_apply,hx,hz,add_zero]
end Polarized
end CodexAIGC.MixedHodge.FieldPolarization