import CodexAIGCFieldPolarizationDuality
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldPolarization
open FieldComplexification FieldDual
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}
theorem form_separatingLeft_of_positive (J : FieldPureHodgeStructure K V k)
    (Q : LinearMap.BilinForm K V)
    (hp : ∀ x : Carrier (K:=K) V, x ≠ 0 → 0 < (fieldWeilHermitian J Q x x).re) :
    Q.SeparatingLeft := by
  have hcomplex : (Q.baseChange ℂ).SeparatingLeft := by
    intro x hx
    by_contra hn
    let z := J.weilEquiv.symm x
    have hz : z ≠ 0 := by
      intro hzero
      have he : J.weilEquiv z = x := J.weilEquiv.apply_symm_apply x
      rw [hzero, map_zero] at he
      exact hn he.symm
    have he : J.weilOperator z = x := J.weilEquiv.apply_symm_apply x
    have hvalue : fieldWeilHermitian J Q z z = 0 := by unfold fieldWeilHermitian; rw [he]; exact hx _
    have hh := hp z hz
    rw [hvalue] at hh
    simp at hh
  intro x hx
  have ht : (1 : ℂ) ⊗ₜ[K] x = 0 := by
    apply hcomplex
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [hx v]
    | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  apply Module.Flat.tensorProduct_mk_injective (R := K) (M := V) (S := ℂ)
  simpa using ht


def formMorphismOfOrthogonal (H : FieldPureHodgeStructure K V k) (Q : LinearMap.BilinForm K V)
    (ho : ∀ p, H.hodge.step (k-p+1) ≤ (H.hodge.step p).orthogonalBilin (Q.baseChange ℂ)) :
    FieldPureHodgeMorphism H (dualityTarget H) where
  linear := Q
  preserves := by
    intro p
    rintro y ⟨x,hx,rfl⟩
    rw [dualityTarget_hodge_step]
    apply (mem_fieldDualAnnihilator _ _).mpr
    intro z hz
    rw [complexified_form_toDual]
    exact ho p hz x hx

theorem form_orthogonal_eq_of_positive (H : FieldPureHodgeStructure K V k)
    (Q : LinearMap.BilinForm K V)
    (ho : ∀ p, H.hodge.step (k-p+1) ≤ (H.hodge.step p).orthogonalBilin (Q.baseChange ℂ))
    (hp : IsPositiveHermitian (fieldWeilHermitian H Q)) (p : ℤ) :
    (H.hodge.step p).orthogonalBilin (Q.baseChange ℂ) = H.hodge.step (k-p+1) := by
  have hi : Function.Injective Q := LinearMap.ker_eq_bot.mp
    (LinearMap.separatingLeft_iff_ker_eq_bot.mp (form_separatingLeft_of_positive H Q hp.2))
  have hs : Function.Surjective Q := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm : Module.finrank K V = Module.finrank K (Module.Dual K V))).mp hi
  have hq : Function.Surjective (LinearMap.baseChange ℂ Q) := by
    simpa only [LinearMap.baseChange_eq_ltensor] using LinearMap.lTensor_surjective ℂ hs
  have hm := (formMorphismOfOrthogonal H Q ho).hodge_step_map_eq p
  change (H.hodge.step p).map (LinearMap.baseChange ℂ Q) =
    LinearMap.range (LinearMap.baseChange ℂ Q) ⊓ (dualityTarget H).hodge.step p at hm
  rw [LinearMap.range_eq_top.mpr hq,top_inf_eq,dualityTarget_hodge_step] at hm
  apply le_antisymm
  · intro x hx
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := H.hodge.step (k-p+1))]
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    let a := FieldDual.dualComplexificationEquiv.symm φ
    have ha : a∈fieldDualAnnihilator (H.hodge.step (k-p+1)) := by
      change FieldDual.dualComplexificationEquiv a ∈ (H.hodge.step (k-p+1)).dualAnnihilator
      simpa only [a,LinearEquiv.apply_symm_apply] using hφ
    rw [← hm] at ha
    obtain ⟨u,hu,heu⟩ := ha
    have hea : FieldDual.dualComplexificationEquiv a=φ := LinearEquiv.apply_symm_apply _ _
    rw [← hea,← heu,complexified_form_toDual]
    exact hx u hu
  · exact ho p

def ofPositiveOrthogonal (H : FieldPureHodgeStructure K V k) (Q : LinearMap.BilinForm K V)
    (parity : ∀ x y, Q x y = (-1:K)^k * Q y x)
    (ho : ∀ p, H.hodge.step (k-p+1) ≤ (H.hodge.step p).orthogonalBilin (Q.baseChange ℂ))
    (hp : IsPositiveHermitian (fieldWeilHermitian H Q)) : FieldPolarization H where
  form := Q
  parity_symmetry := parity
  hodge_orthogonal := form_orthogonal_eq_of_positive H Q ho hp
  positive_hermitian := hp
end CodexAIGC.MixedHodge.FieldPolarization