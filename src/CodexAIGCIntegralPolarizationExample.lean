import CodexAIGCCoefficientPolarization
import CodexAIGCRealHodgeMonoidalHelpers
import CodexAIGCIntegralPolarizationObstruction
import Mathlib.RingTheory.TensorProduct.Maps
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.IntegralPolarizationExample

def hodge : CoefficientHodgeStructure ℤ ℤ where
  realHodge := RealHodgeStructure.concentratedZero (ℝ ⊗[ℤ] ℤ)

theorem weight_zero : hodge.IsWeight 0 := by
  intro i hi
  simp only [hodge, RealHodgeStructure.concentratedZero]
  have hn : i ≠ (0,0) := by intro he; subst i; simp at hi
  simp [hn]

def coordinate : (ℂ ⊗[ℤ] ℤ) ≃ₗ[ℂ] ℂ := TensorProduct.AlgebraTensorModule.rid ℤ ℂ ℂ

@[simp] theorem coordinate_tmul (z : ℂ) (a : ℤ) : coordinate (z ⊗ₜ[ℤ] a) = a • z := rfl

theorem coordinate_conj (x : ℂ ⊗[ℤ] ℤ) :
    coordinate (CoefficientRealification.conj x) = star (coordinate x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z a => simp [Algebra.smul_def]
  | add x y hx hy => simp [hx,hy]

def form : LinearMap.BilinForm ℤ ℤ := (2 : ℤ) • LinearMap.mul ℤ ℤ

@[simp] theorem form_apply (a b : ℤ) : form a b = 2*a*b := by simp [form]; ring

theorem complexForm_apply (x y : ℂ ⊗[ℤ] ℤ) :
    form.baseChange ℂ x y = 2 * coordinate x * coordinate y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w b => simp [LinearMap.BilinForm.baseChange_tmul,Algebra.smul_def]; ring
    | add y t hy ht => simp only [map_add,hy,ht]; ring
  | add x t hx ht => simp only [map_add,LinearMap.add_apply,hx,ht]; ring

theorem weil_apply (x : ℂ ⊗[ℤ] ℤ) : hodge.weilEquiv x = x := by
  have hw := hodge.realHodge.realWeilEquiv_component 0 0
    (⟨CoefficientRealification.complexEquiv.symm x,by simp [hodge,RealHodgeStructure.concentratedZero]⟩)
  change CoefficientRealification.complexEquiv
    ((hodge.realHodge.realWeilEquiv.toLinearMap.baseChange ℂ)
      (CoefficientRealification.complexEquiv.symm x)) = x
  simp only [sub_self,zpow_zero,one_smul] at hw
  rw [hw,LinearEquiv.apply_symm_apply]

theorem hodge_step (p : ℤ) : hodge.hodge.step p = if p ≤ 0 then ⊤ else ⊥ := by
  change (⨆ i : ℤ × ℤ, ⨆ (_ : p ≤ i.1),
    if i=(0,0) then (⊤ : Submodule ℂ (RealComplexification.Carrier (ℝ ⊗[ℤ] ℤ))) else ⊥).comap
      CoefficientRealification.complexEquiv.symm.toLinearMap = _
  have he : (⨆ i : ℤ × ℤ, ⨆ (_ : p ≤ i.1),
    if i=(0,0) then (⊤ : Submodule ℂ (RealComplexification.Carrier (ℝ ⊗[ℤ] ℤ))) else ⊥) =
      if p ≤ 0 then (⊤ : Submodule ℂ (RealComplexification.Carrier (ℝ ⊗[ℤ] ℤ))) else ⊥ := by
    by_cases hp : p ≤ 0
    · simp only [if_pos hp]
      apply top_unique
      exact le_iSup_of_le (0,0) (le_iSup_of_le hp (by simp))
    · simp only [if_neg hp]
      apply eq_bot_iff.mpr
      refine iSup_le fun i => iSup_le fun hi => ?_
      by_cases he : i=(0,0)
      · subst i; exact (hp hi).elim
      · simp [he]
  rw [he]
  split <;> simp [LinearMap.ker_eq_bot.mpr CoefficientRealification.complexEquiv.symm.injective]

def polarization : CoefficientPolarization hodge 0 weight_zero where
  form := form
  parity_symmetry := by intro a b; simp; ring
  hodge_orthogonal := by
    intro p
    rw [hodge_step,hodge_step]
    by_cases hp : p ≤ 0
    · simp only [if_pos hp,show ¬(0-p+1 ≤ 0) by omega,if_false]
      apply eq_bot_iff.mpr
      intro x hx
      have hz := hx (coordinate.symm 1) Submodule.mem_top
      change form.baseChange ℂ (coordinate.symm 1) x = 0 at hz
      rw [complexForm_apply,LinearEquiv.apply_symm_apply,mul_one] at hz
      have hxz : coordinate x = 0 := by exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
      exact coordinate.injective (by simpa using hxz)
    · simp only [if_neg hp,show 0-p+1 ≤ 0 by omega,if_true]
      change (form.baseChange ℂ).orthogonal ⊥ = ⊤
      exact LinearMap.BilinForm.orthogonal_bot
  positive_hermitian := by
    constructor
    · intro x y
      simp only [coefficientWeilHermitian,weil_apply,complexForm_apply,coordinate_conj]
      norm_num
      ring
    · intro x hx
      have hc : coordinate x ≠ 0 := by intro hz; apply hx; exact coordinate.injective (by simpa using hz)
      simp only [coefficientWeilHermitian,weil_apply,complexForm_apply,coordinate_conj]
      have hn := Complex.normSq_pos.mpr hc
      simp only [Complex.mul_re,Complex.star_def]
      norm_num
      nlinarith [Complex.normSq_apply (coordinate x)]

theorem pairing_not_surjective : ¬ Function.Surjective (form (1:ℤ)) := by
  have he : form (1:ℤ) = IntegralPolarizationObstruction.twoMap := by
    apply LinearMap.ext; intro a; change 2*(1*a)=2*a; simp
  rw [he]; exact IntegralPolarizationObstruction.twoMap_not_surjective

theorem pairing_no_retraction (r : ℤ →ₗ[ℤ] ℤ) :
    r.comp (form (1:ℤ)) ≠ LinearMap.id := by
  have he : form (1:ℤ) = IntegralPolarizationObstruction.twoMap := by
    apply LinearMap.ext; intro a; change 2*(1*a)=2*a; simp
  rw [he]
  exact IntegralPolarizationObstruction.twoMap_no_retraction r
end CodexAIGC.MixedHodge.IntegralPolarizationExample