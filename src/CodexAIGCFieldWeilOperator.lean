import CodexAIGCFieldPureMorphisms
import Mathlib.Analysis.Complex.Basic

/-! The Weil operator on the actual complexification, defined by the internal Hodge decomposition. -/
noncomputable section

namespace CodexAIGC.MixedHodge.FieldPureHodgeStructure

open FieldComplexification

variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  {k : ℤ}

def diagonalOperator (H : FieldPureHodgeStructure K V k) (a : ℤ → ℂ) :
    Carrier (K := K) V →ₗ[ℂ] Carrier (K := K) V :=
  (DirectSum.toModule ℂ ℤ (Carrier (K := K) V)
    (fun p => a p • (H.component p (k - p)).subtype)).comp H.decompositionEquiv.symm.toLinearMap

theorem diagonalOperator_apply (H : FieldPureHodgeStructure K V k) (a : ℤ → ℂ) (p : ℤ)
    (x : H.component p (k - p)) : H.diagonalOperator a x = a p • (x : Carrier (K := K) V) := by
  have hi : H.decompositionEquiv.symm (x : Carrier (K := K) V) =
      DirectSum.lof ℂ ℤ (fun r => H.component r (k - r)) p x := by
    apply H.decompositionEquiv.injective
    simp only [LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, H.decompositionEquiv_of]
  simp only [diagonalOperator, LinearMap.comp_apply, LinearEquiv.coe_coe, hi,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]

omit [FiniteDimensional K U] in
theorem linearMap_ext_components (H : FieldPureHodgeStructure K V k)
    {f g : Carrier (K := K) V →ₗ[ℂ] Carrier (K := K) U}
    (h : ∀ p, ∀ x : H.component p (k - p), f x = g x) : f = g := by
  have he : f.comp H.decompositionEquiv.toLinearMap =
      g.comp H.decompositionEquiv.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro p
    ext x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of,
      H.decompositionEquiv_of] using h p x
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := H.decompositionEquiv.surjective x
  exact congrArg (fun t => t y) he

theorem diagonalOperator_comp (H : FieldPureHodgeStructure K V k) (a b : ℤ → ℂ) :
    (H.diagonalOperator a).comp (H.diagonalOperator b) =
      H.diagonalOperator (fun p => a p * b p) := by
  apply H.linearMap_ext_components
  intro p x
  simp only [LinearMap.comp_apply, H.diagonalOperator_apply, map_smul]
  simpa only [mul_smul] using smul_comm (b p) (a p) (x : Carrier (K := K) V)

theorem diagonalOperator_const (H : FieldPureHodgeStructure K V k) (r : ℂ) :
    H.diagonalOperator (fun _ => r) = r • LinearMap.id := by
  apply H.linearMap_ext_components
  intro p x
  simp only [H.diagonalOperator_apply, LinearMap.smul_apply, LinearMap.id_apply]

/-- The scalar on type `(p,k-p)` is exactly `i^(p-(k-p))`. -/
def weilOperator (H : FieldPureHodgeStructure K V k) : Carrier (K := K) V →ₗ[ℂ] Carrier (K := K) V :=
  H.diagonalOperator (fun p => Complex.I ^ (p - (k - p)))

theorem weilOperator_apply (H : FieldPureHodgeStructure K V k) (p : ℤ)
    (x : H.component p (k - p)) :
    H.weilOperator x = Complex.I ^ (p - (k - p)) • (x : Carrier (K := K) V) :=
  H.diagonalOperator_apply _ p x

theorem weilOperator_squared (H : FieldPureHodgeStructure K V k) :
    H.weilOperator.comp H.weilOperator = ((-1 : ℂ) ^ k) • LinearMap.id := by
  change (H.diagonalOperator _).comp (H.diagonalOperator _) = _
  rw [H.diagonalOperator_comp, ← H.diagonalOperator_const]
  congr 1
  funext p
  rw [← mul_zpow, ← pow_two, Complex.I_sq]
  have he : p - (k - p) = 2 * p - k := by omega
  rw [he, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
  norm_num
  simp [← inv_zpow]

theorem diagonalOperator_natural (H : FieldPureHodgeStructure K V k) (G : FieldPureHodgeStructure K U k)
    (f : FieldPureHodgeMorphism H G) (a : ℤ → ℂ) :
    (f.linear.baseChange ℂ).comp (H.diagonalOperator a) =
      (G.diagonalOperator a).comp (f.linear.baseChange ℂ) := by
  apply H.linearMap_ext_components
  intro p x
  have hx : f.linear.baseChange ℂ (x : Carrier (K := K) V) ∈ G.component p (k - p) :=
    f.preserves_component p (k - p) x.property
  simpa only [LinearMap.comp_apply, H.diagonalOperator_apply, map_smul] using
    (G.diagonalOperator_apply a p ⟨f.linear.baseChange ℂ x, hx⟩).symm

theorem weilOperator_natural (H : FieldPureHodgeStructure K V k) (G : FieldPureHodgeStructure K U k)
    (f : FieldPureHodgeMorphism H G) :
    (f.linear.baseChange ℂ).comp H.weilOperator =
      G.weilOperator.comp (f.linear.baseChange ℂ) :=
  H.diagonalOperator_natural G f _

omit [FiniteDimensional K U] in
theorem addHom_ext_components (H : FieldPureHodgeStructure K V k)
    {f g : Carrier (K := K) V →+ Carrier (K := K) U}
    (h : ∀ p, ∀ x : H.component p (k - p), f x = g x) : f = g := by
  have he : f.comp H.decompositionEquiv.toAddMonoidHom =
      g.comp H.decompositionEquiv.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro p x
    change f (H.decompositionEquiv (DirectSum.of _ p x)) =
      g (H.decompositionEquiv (DirectSum.of _ p x))
    rw [H.decompositionEquiv_of]
    exact h p x
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := H.decompositionEquiv.surjective x
  exact congrArg (fun t => t y) he

/-- The Weil operator commutes with the genuine semilinear conjugation. -/
theorem weilOperator_conjugation (H : FieldPureHodgeStructure K V k) (x : Carrier (K := K) V) :
    conj (H.weilOperator x) = H.weilOperator (conj x) := by
  have he : conj.toAddMonoidHom.comp H.weilOperator.toAddMonoidHom =
      H.weilOperator.toAddMonoidHom.comp conj.toAddMonoidHom := by
    apply H.addHom_ext_components
    intro p v
    have hv : conj (v : Carrier (K := K) V) ∈ H.component (k - p) (k - (k - p)) := by
      rw [show k - (k - p) = p by omega, ← H.conj_component p (k - p), mem_conjSubmodule,
        conj_conj]
      exact v.property
    change conj (H.weilOperator v) = H.weilOperator (conj (v : Carrier (K := K) V))
    rw [H.weilOperator_apply, conj_smul]
    rw [H.weilOperator_apply (k - p) ⟨conj v, hv⟩]
    congr 1
    rw [star_zpow₀]
    rw [show star Complex.I = -Complex.I from Complex.conj_I]
    rw [← Complex.inv_I, inv_zpow, ← zpow_neg]
    congr 1
    omega
  exact congrArg (fun t => t x) he

/-- Invertibility is derived from the square formula, with an explicit inverse. -/
def weilEquiv (H : FieldPureHodgeStructure K V k) : Carrier (K := K) V ≃ₗ[ℂ] Carrier (K := K) V :=
  LinearEquiv.ofLinear H.weilOperator ((((-1 : ℂ) ^ k)⁻¹) • H.weilOperator)
    (by
      rw [LinearMap.comp_smul, H.weilOperator_squared, smul_smul,
        inv_mul_cancel₀ (zpow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)), one_smul])
    (by
      rw [LinearMap.smul_comp, H.weilOperator_squared, smul_smul,
        inv_mul_cancel₀ (zpow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)), one_smul])

@[simp] theorem weilEquiv_apply (H : FieldPureHodgeStructure K V k) (x : Carrier (K := K) V) :
    H.weilEquiv x = H.weilOperator x := rfl

end CodexAIGC.MixedHodge.FieldPureHodgeStructure
