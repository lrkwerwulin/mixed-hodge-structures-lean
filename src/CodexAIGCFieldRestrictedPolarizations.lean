import CodexAIGCFieldPolarizationDuality
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open FieldComplexification FieldDual
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k : ℤ}
  {H : FieldPureHodgeStructure K V k} {J : FieldPureHodgeStructure K U k}
namespace FieldPolarization
def restrictedForm (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H) :
    LinearMap.BilinForm K U := P.form.compl₁₂ f.linear f.linear

theorem restrictedForm_complex (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (x y : Carrier (K:=K) U) :
    (P.restrictedForm f).baseChange ℂ x y =
      P.form.baseChange ℂ (f.linear.baseChange ℂ x) (f.linear.baseChange ℂ y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

theorem restrictedForm_weil (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (x y : Carrier (K:=K) U) :
    fieldWeilHermitian J (P.restrictedForm f) x y =
      fieldWeilHermitian H P.form (f.linear.baseChange ℂ x) (f.linear.baseChange ℂ y) := by
  unfold fieldWeilHermitian
  rw [P.restrictedForm_complex, baseChange_conj]
  have he := congrArg (fun t => t x) (J.weilOperator_natural H f)
  change f.linear.baseChange ℂ (J.weilOperator x) = H.weilOperator (f.linear.baseChange ℂ x) at he
  rw [he]

theorem restrictedForm_positive (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) (x : Carrier (K:=K) U) (hx : x ≠ 0) :
    0 < (fieldWeilHermitian J (P.restrictedForm f) x x).re := by
  rw [P.restrictedForm_weil]
  apply P.positive
  intro hz
  have hiC : Function.Injective (f.linear.baseChange ℂ) := by
    simpa only [LinearMap.baseChange_eq_ltensor] using
      (Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) f.linear hi)
  exact hx (hiC (by simpa using hz))

private theorem separatingLeft_of_positive (J : FieldPureHodgeStructure K U k)
    (Q : LinearMap.BilinForm K U)
    (hp : ∀ x : Carrier (K:=K) U, x ≠ 0 → 0 < (fieldWeilHermitian J Q x x).re) :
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
  apply Module.Flat.tensorProduct_mk_injective (R := K) (M := U) (S := ℂ)
  simpa using ht

theorem restrictedForm_injective (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : Function.Injective (P.restrictedForm f) :=
  LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp
    (separatingLeft_of_positive J _ (P.restrictedForm_positive f hi)))

theorem restrictedForm_bijective (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : Function.Bijective (P.restrictedForm f) := by
  refine ⟨P.restrictedForm_injective f hi, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm : Module.finrank K U = Module.finrank K (Module.Dual K U))).mp
      (P.restrictedForm_injective f hi)

def orthogonalMorphism (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H) :
    FieldPureHodgeMorphism H (dualityTarget J) := f.tateDual.comp P.dualityMorphism

def restrictedMorphism (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H) :
    FieldPureHodgeMorphism J (dualityTarget J) := (P.orthogonalMorphism f).comp f

theorem restrictedMorphism_linear (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H) :
    (P.restrictedMorphism f).linear = P.restrictedForm f := rfl

/-- Strictness of the genuine restricted form gives the exact annihilator filtration. -/
theorem restrictedForm_hodge_map (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) (p : ℤ) :
    (J.hodge.step p).map (LinearMap.baseChange ℂ (P.restrictedForm f)) =
      fieldDualAnnihilator (J.hodge.step (k-p+1)) := by
  have hm := (P.restrictedMorphism f).hodge_step_map_eq p
  have hq : Function.Surjective (LinearMap.baseChange ℂ (P.restrictedForm f)) := by
    simpa only [LinearMap.baseChange_eq_ltensor] using
      (LinearMap.lTensor_surjective ℂ (P.restrictedForm_bijective f hi).2)
  rw [restrictedMorphism_linear,LinearMap.range_eq_top.mpr hq,top_inf_eq] at hm
  simpa only [dualityTarget_hodge_step] using hm

/-- Full orthogonal-filtration equality for the actual restricted form. -/
theorem restrictedForm_hodge_orthogonal (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) (p : ℤ) :
    (J.hodge.step p).orthogonalBilin ((P.restrictedForm f).baseChange ℂ) =
      J.hodge.step (k-p+1) := by
  apply le_antisymm
  · intro x hx
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := J.hodge.step (k-p+1))]
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    let a := FieldDual.dualComplexificationEquiv.symm φ
    have ha : a∈fieldDualAnnihilator (J.hodge.step (k-p+1)) := by
      change FieldDual.dualComplexificationEquiv a ∈ (J.hodge.step (k-p+1)).dualAnnihilator
      simpa only [a,LinearEquiv.apply_symm_apply] using hφ
    rw [← P.restrictedForm_hodge_map f hi p] at ha
    obtain ⟨u,hu,heu⟩ := ha
    have hea : FieldDual.dualComplexificationEquiv a=φ := LinearEquiv.apply_symm_apply _ _
    rw [← hea,← heu,complexified_form_toDual]
    exact hx u hu
  · intro x hx u hu
    change (P.restrictedForm f).baseChange ℂ u x=0
    rw [P.restrictedForm_complex]
    have hf : f.linear.baseChange ℂ x ∈
        (H.hodge.step p).orthogonalBilin (P.form.baseChange ℂ) := by
      rw [P.hodge_orthogonal]
      exact f.preserves_step (k-p+1) hx
    exact hf (f.linear.baseChange ℂ u) (f.preserves_step p hu)

/-- The actual restricted coefficient-field form satisfies all polarization conditions. -/
def restrict (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : FieldPolarization J where
  form := P.restrictedForm f
  parity_symmetry := by
    intro x y
    exact P.parity_symmetry (f.linear x) (f.linear y)
  hodge_orthogonal := P.restrictedForm_hodge_orthogonal f hi
  positive_hermitian := by
    constructor
    · intro x y
      rw [P.restrictedForm_weil,P.restrictedForm_weil]
      exact P.hermitian_symmetry _ _
    · exact P.restrictedForm_positive f hi

@[simp] theorem restrict_form (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : (P.restrict f hi).form=P.restrictedForm f := rfl



end FieldPolarization
end CodexAIGC.MixedHodge
