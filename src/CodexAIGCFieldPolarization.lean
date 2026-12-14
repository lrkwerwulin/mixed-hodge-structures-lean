import CodexAIGCFieldWeilOperator
import CodexAIGCPolarization
/-! Field-coefficient polarizations with the actual extended bilinear form and Weil operator. -/
noncomputable section

namespace CodexAIGC.MixedHodge

open FieldComplexification

variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}

/-- The function in Definition 2.9 is formed from the genuine coefficient-field bilinear form. -/
def fieldWeilHermitian (H : FieldPureHodgeStructure K V k) (Q : LinearMap.BilinForm K V)
    (x y : Carrier (K := K) V) : ℂ := Q.baseChange ℂ (H.weilOperator x) (conj y)

/-- The real-embedded field case of Peters--Steenbrink Definition 2.9. -/
structure FieldPolarization (H : FieldPureHodgeStructure K V k) where
  form : LinearMap.BilinForm K V
  parity_symmetry : ∀ x y, form x y = (-1 : K) ^ k * form y x
  hodge_orthogonal : ∀ p,
    (H.hodge.step p).orthogonalBilin (form.baseChange ℂ) = H.hodge.step (k - p + 1)
  positive_hermitian : IsPositiveHermitian (fieldWeilHermitian H form)

namespace FieldPolarization

variable {H : FieldPureHodgeStructure K V k}

theorem hermitian_symmetry (P : FieldPolarization H) (x y : Carrier (K := K) V) :
    fieldWeilHermitian H P.form x y = star (fieldWeilHermitian H P.form y x) :=
  P.positive_hermitian.1 x y

theorem positive (P : FieldPolarization H) (x : Carrier (K := K) V) (hx : x ≠ 0) :
    0 < (fieldWeilHermitian H P.form x x).re := P.positive_hermitian.2 x hx

theorem diagonal_real (P : FieldPolarization H) (x : Carrier (K := K) V) :
    (fieldWeilHermitian H P.form x x).im = 0 := by
  have h := congrArg Complex.im (P.hermitian_symmetry x x)
  change (fieldWeilHermitian H P.form x x).im = -(fieldWeilHermitian H P.form x x).im at h
  linarith

/-- Nondegeneracy follows from positivity and the proved invertibility of the Weil operator. -/
theorem complexForm_separatingLeft (P : FieldPolarization H) :
    (P.form.baseChange ℂ).SeparatingLeft := by
  intro x hx
  by_contra hn
  let z := H.weilEquiv.symm x
  have hz : z ≠ 0 := by
    intro hzero
    have h := H.weilEquiv.apply_symm_apply x
    change H.weilEquiv z = x at h
    rw [hzero, map_zero] at h
    exact hn h.symm
  have he : H.weilOperator z = x := H.weilEquiv.apply_symm_apply x
  have hvalue : fieldWeilHermitian H P.form z z = 0 := by
    unfold fieldWeilHermitian
    rw [he]
    exact hx (conj z)
  have hpos := P.positive z hz
  rw [hvalue] at hpos
  simp at hpos

theorem complexForm_parity_symmetry (P : FieldPolarization H) (x y : Carrier (K := K) V) :
    P.form.baseChange ℂ x y = (-1 : ℂ) ^ k * P.form.baseChange ℂ y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w =>
      simp only [LinearMap.BilinForm.baseChange_tmul]
      rw [P.parity_symmetry v w]
      simp only [Algebra.smul_def, map_mul, map_zpow₀, map_neg, map_one]
      ring
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz, mul_add]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add]

theorem complexForm_nondegenerate (P : FieldPolarization H) :
    (P.form.baseChange ℂ).Nondegenerate := by
  refine ⟨P.complexForm_separatingLeft, ?_⟩
  intro y hy
  apply P.complexForm_separatingLeft y
  intro x
  rw [P.complexForm_parity_symmetry, hy x, mul_zero]

theorem form_separatingLeft (P : FieldPolarization H) : P.form.SeparatingLeft := by
  intro x hx
  have ht : (1 : ℂ) ⊗ₜ[K] x = 0 := by
    apply P.complexForm_separatingLeft
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [hx v]
    | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  apply Module.Flat.tensorProduct_mk_injective (R := K) (M := V) (S := ℂ)
  simpa using ht

theorem form_nondegenerate (P : FieldPolarization H) : P.form.Nondegenerate := by
  refine ⟨P.form_separatingLeft, ?_⟩
  intro y hy
  apply P.form_separatingLeft y
  intro x
  rw [P.parity_symmetry, hy x, mul_zero]

theorem form_injective (P : FieldPolarization H) : Function.Injective P.form :=
  LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp P.form_separatingLeft)

theorem form_surjective (P : FieldPolarization H) : Function.Surjective P.form :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm : Module.finrank K V = Module.finrank K (Module.Dual K V))).mp
      P.form_injective

/-- The actual coefficient-field isomorphism from a polarized space to its dual. -/
def dualityEquiv (P : FieldPolarization H) : V ≃ₗ[K] Module.Dual K V :=
  LinearEquiv.ofBijective P.form ⟨P.form_injective, P.form_surjective⟩


end FieldPolarization
end CodexAIGC.MixedHodge
