import CodexAIGCWeilOperator
import CodexAIGCPureDual
import CodexAIGCPureTateTwist
import CodexAIGCPureIsomorphisms
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rational polarizations with the actual extended bilinear form and Weil operator. -/
noncomputable section

namespace CodexAIGC.MixedHodge

open Complexification

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {k : ℤ}

/-- Positive definiteness for a Hermitian form, including its Hermitian symmetry. -/
def IsPositiveHermitian {M : Type*} [Zero M] (h : M → M → ℂ) : Prop :=
  (∀ x y, h x y = star (h y x)) ∧ (∀ x, x ≠ 0 → 0 < (h x x).re)

/-- The function in Definition 2.9 is formed from the genuine rational bilinear form. -/
def weilHermitian (H : PureHodgeStructure V k) (Q : LinearMap.BilinForm ℚ V)
    (x y : Carrier V) : ℂ := Q.baseChange ℂ (H.weilOperator x) (conj y)

/-- The rational subcase of Peters--Steenbrink Definition 2.9. -/
structure RationalPolarization (H : PureHodgeStructure V k) where
  form : LinearMap.BilinForm ℚ V
  parity_symmetry : ∀ x y, form x y = (-1 : ℚ) ^ k * form y x
  hodge_orthogonal : ∀ p,
    (H.hodge.step p).orthogonalBilin (form.baseChange ℂ) = H.hodge.step (k - p + 1)
  positive_hermitian : IsPositiveHermitian (weilHermitian H form)

namespace RationalPolarization

variable {H : PureHodgeStructure V k}

theorem hermitian_symmetry (P : RationalPolarization H) (x y : Carrier V) :
    weilHermitian H P.form x y = star (weilHermitian H P.form y x) :=
  P.positive_hermitian.1 x y

theorem positive (P : RationalPolarization H) (x : Carrier V) (hx : x ≠ 0) :
    0 < (weilHermitian H P.form x x).re := P.positive_hermitian.2 x hx

theorem diagonal_real (P : RationalPolarization H) (x : Carrier V) :
    (weilHermitian H P.form x x).im = 0 := by
  have h := congrArg Complex.im (P.hermitian_symmetry x x)
  change (weilHermitian H P.form x x).im = -(weilHermitian H P.form x x).im at h
  linarith

/-- Nondegeneracy follows from positivity and the proved invertibility of the Weil operator. -/
theorem complexForm_separatingLeft (P : RationalPolarization H) :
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
  have hvalue : weilHermitian H P.form z z = 0 := by
    unfold weilHermitian
    rw [he]
    exact hx (conj z)
  have hpos := P.positive z hz
  rw [hvalue] at hpos
  simp at hpos

theorem complexForm_parity_symmetry (P : RationalPolarization H) (x y : Carrier V) :
    P.form.baseChange ℂ x y = (-1 : ℂ) ^ k * P.form.baseChange ℂ y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w =>
      simp only [LinearMap.BilinForm.baseChange_tmul, Rat.smul_def]
      rw [P.parity_symmetry v w]
      push_cast
      ring
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz, mul_add]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add]

theorem complexForm_nondegenerate (P : RationalPolarization H) :
    (P.form.baseChange ℂ).Nondegenerate := by
  refine ⟨P.complexForm_separatingLeft, ?_⟩
  intro y hy
  apply P.complexForm_separatingLeft y
  intro x
  rw [P.complexForm_parity_symmetry, hy x, mul_zero]

theorem form_separatingLeft (P : RationalPolarization H) : P.form.SeparatingLeft := by
  intro x hx
  have ht : (1 : ℂ) ⊗ₜ[ℚ] x = 0 := by
    apply P.complexForm_separatingLeft
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [hx v]
    | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  apply Module.Flat.tensorProduct_mk_injective (R := ℚ) (M := V) (S := ℂ)
  simpa using ht

theorem form_nondegenerate (P : RationalPolarization H) : P.form.Nondegenerate := by
  refine ⟨P.form_separatingLeft, ?_⟩
  intro y hy
  apply P.form_separatingLeft y
  intro x
  rw [P.parity_symmetry, hy x, mul_zero]

theorem form_injective (P : RationalPolarization H) : Function.Injective P.form :=
  LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp P.form_separatingLeft)

theorem form_surjective (P : RationalPolarization H) : Function.Surjective P.form :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm : Module.finrank ℚ V = Module.finrank ℚ (Module.Dual ℚ V))).mp
      P.form_injective

/-- The actual rational isomorphism from a polarized space to its dual. -/
def dualityEquiv (P : RationalPolarization H) : V ≃ₗ[ℚ] Module.Dual ℚ V :=
  LinearEquiv.ofBijective P.form ⟨P.form_injective, P.form_surjective⟩

theorem complexified_form_toDual (Q : LinearMap.BilinForm ℚ V) (x y : Carrier V) :
    dualComplexificationEquiv ((LinearMap.baseChange ℂ Q) x) y =
      Q.baseChange ℂ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [Rat.smul_def, mul_assoc, mul_comm]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

def dualityTarget (H : PureHodgeStructure V k) : PureHodgeStructure (Module.Dual ℚ V) k :=
  (H.dual.tateTwist (-k)).reweight (by omega)

/-- The bilinear form is a Hodge morphism to the correctly Tate-twisted dual. -/
def dualityMorphism (P : RationalPolarization H) : PureHodgeMorphism H (dualityTarget H) where
  linear := P.form
  preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    rw [dualityTarget, PureHodgeStructure.reweight_hodge_step,
      PureHodgeStructure.tateTwist_hodge_step, PureHodgeStructure.dual_hodge_step]
    change (LinearMap.baseChange ℂ P.form) x ∈ rationalDualAnnihilator (H.hodge.step (1-(p + -k)))
    rw [show 1-(p + -k) = k-p+1 by omega]
    apply (mem_rationalDualAnnihilator _ _).mpr
    intro z hz
    rw [complexified_form_toDual]
    have horth : z ∈ (H.hodge.step p).orthogonalBilin (P.form.baseChange ℂ) := by
      rw [P.hodge_orthogonal]
      exact hz
    exact horth x hx

def sourceObject (H : PureHodgeStructure V k) : PureHodgeCat k where
  carrier := ModuleCat.of ℚ V
  hodge := H

def dualObject (H : PureHodgeStructure V k) : PureHodgeCat k where
  carrier := ModuleCat.of ℚ (Module.Dual ℚ V)
  hodge := dualityTarget H

/-- Corollary 2.11, in the finite-dimensional rational Tate-basis presentation. -/
def dualityIso (P : RationalPolarization H) :
    sourceObject H ≅ dualObject H :=
  PureHodgeCat.isoOfBijective P.dualityMorphism ⟨P.form_injective, P.form_surjective⟩

@[simp] theorem dualityIso_hom_linear (P : RationalPolarization H) :
    P.dualityIso.hom.linear = P.form := rfl

end RationalPolarization

end CodexAIGC.MixedHodge
