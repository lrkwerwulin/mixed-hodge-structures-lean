import CodexAIGCWeilOperator

/-! Real points of the Deligne torus, with Definition 2.6's inverse character convention.
The source's later assertion that `h(i)` equals (II-7) has the opposite sign:
with these characters `h(-i)` is the Weil operator and `h(i)` its inverse.
These are genuine group homomorphisms of real points, not algebraic-group classification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped DirectSum
namespace CodexAIGC.MixedHodge
namespace HodgeTorus
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

def decompositionEquiv (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) :
    (⨁ p : ℤ,D p) ≃ₗ[ℂ] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap D) hD

@[simp] theorem decompositionEquiv_of (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D)
    (p : ℤ) (x : D p) : decompositionEquiv D hD (DirectSum.of (fun r => D r) p x) = (x : M) :=
  DirectSum.coeLinearMap_of D p x

def diagonal (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) (a : ℤ → ℂ) : M →ₗ[ℂ] M :=
  (DirectSum.toModule ℂ ℤ M (fun p => a p • (D p).subtype)).comp
    (decompositionEquiv D hD).symm.toLinearMap

theorem diagonal_apply (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D)
    (a : ℤ → ℂ) (p : ℤ) (x : D p) : diagonal D hD a x = a p • (x : M) := by
  have hi : (decompositionEquiv D hD).symm (x : M) = DirectSum.lof ℂ ℤ (fun r => D r) p x := by
    apply (decompositionEquiv D hD).injective
    simp only [LinearEquiv.apply_symm_apply,DirectSum.lof_eq_of,decompositionEquiv_of]
  simp only [diagonal,LinearMap.comp_apply,LinearEquiv.coe_coe,hi,
    DirectSum.toModule_lof,LinearMap.smul_apply,Submodule.subtype_apply]

theorem linear_ext (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D)
    {f g : M →ₗ[ℂ] M} (h : ∀ p,∀ x : D p,f x=g x) : f=g := by
  have he : f.comp (decompositionEquiv D hD).toLinearMap =
      g.comp (decompositionEquiv D hD).toLinearMap := by
    apply DirectSum.linearMap_ext
    intro p
    ext x
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,DirectSum.lof_eq_of,
      decompositionEquiv_of] using h p x
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (decompositionEquiv D hD).surjective x
  exact congrArg (fun t => t y) he

theorem diagonal_comp (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) (a b : ℤ → ℂ) :
    (diagonal D hD a).comp (diagonal D hD b) = diagonal D hD (fun p => a p*b p) := by
  apply linear_ext D hD
  intro p x
  simp only [LinearMap.comp_apply,diagonal_apply,map_smul]
  simpa only [mul_smul] using smul_comm (b p) (a p) (x : M)

theorem diagonal_const (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) (c : ℂ) :
    diagonal D hD (fun _ => c) = c • LinearMap.id := by
  apply linear_ext D hD
  intro p x
  simp only [diagonal_apply,LinearMap.smul_apply,LinearMap.id_apply]

/-- Each nonzero character gives an actual invertible complex-linear operator. -/
def diagonalEquiv (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) (a : ℤ → ℂˣ) : M ≃ₗ[ℂ] M :=
  LinearEquiv.ofLinear (diagonal D hD (fun p => (a p : ℂ)))
    (diagonal D hD (fun p => ((a p)⁻¹ : ℂˣ)))
    (by rw [diagonal_comp]; simpa only [Units.val_inv_eq_inv_val,Units.val_mul,Units.mul_inv,
      Units.val_one,one_smul,mul_inv_cancel₀ (Units.ne_zero (a _))] using diagonal_const D hD 1)
    (by rw [diagonal_comp]; simpa only [Units.val_inv_eq_inv_val,Units.val_mul,Units.inv_mul,
      Units.val_one,one_smul,inv_mul_cancel₀ (Units.ne_zero (a _))] using diagonal_const D hD 1)

/-- The inverse characters `a^(-p)b^(-q)` of Definition 2.6. -/
def character (p q : ℤ) : (ℂˣ × ℂˣ) →* ℂˣ where
  toFun z := z.1^(-p)*z.2^(-q)
  map_one' := by simp
  map_mul' := by intro z w; simp only [Prod.fst_mul,Prod.snd_mul,mul_zpow]; ac_rfl

/-- Actual complex points act on the internal pure decomposition. -/
def complexAction (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) (k : ℤ) :
    (ℂˣ × ℂˣ) →* (M ≃ₗ[ℂ] M) where
  toFun z := diagonalEquiv D hD (fun p => character p (k-p) z)
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    change diagonal D hD _ = LinearMap.id
    simpa only [map_one,Units.val_one,one_smul] using diagonal_const D hD 1
  map_mul' := by
    intro z w
    apply LinearEquiv.toLinearMap_injective
    change diagonal D hD _ = (diagonal D hD _).comp (diagonal D hD _)
    rw [diagonal_comp]
    congr 1
    funext p
    simp only [map_mul,Units.val_mul]


/-- The two complex characters act on the actual internal summands. -/
theorem complexAction_apply (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) (k p : ℤ)
    (z : ℂˣ × ℂˣ) (x : D p) : complexAction D hD k z x =
      ((z.1:ℂ)^(-p)*(z.2:ℂ)^(-(k-p))) • (x : M) := by
  change diagonal D hD _ x = _
  rw [diagonal_apply]
  simp [character]
/-- The real points embed as `(z,conj z)` in the complex points. -/
def realEmbedding : ℂˣ →* (ℂˣ × ℂˣ) where
  toFun z := (z,star z)
  map_one' := by simp
  map_mul' := by intro z w; simp

def realAction (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) (k : ℤ) :
    ℂˣ →* (M ≃ₗ[ℂ] M) := (complexAction D hD k).comp realEmbedding

theorem realAction_apply (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) (k p : ℤ)
    (z : ℂˣ) (x : D p) : realAction D hD k z x =
      ((z:ℂ)^(-p)*(star (z:ℂ))^(-(k-p))) • (x : M) := by
  change diagonal D hD _ x = _
  rw [diagonal_apply]
  simp [character,realEmbedding]

theorem add_ext (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D)
    {f g : M →+ M} (h : ∀ p,∀ x : D p,f x=g x) : f=g := by
  have he : f.comp (decompositionEquiv D hD).toAddMonoidHom =
      g.comp (decompositionEquiv D hD).toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro p x
    change f (decompositionEquiv D hD (DirectSum.of _ p x)) =
      g (decompositionEquiv D hD (DirectSum.of _ p x))
    rw [decompositionEquiv_of]
    exact h p x
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := (decompositionEquiv D hD).surjective x
  exact congrArg (fun t => t y) he

/-- The real-points action is genuinely compatible with the actual semilinear conjugation. -/
theorem realAction_conjugation (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) (k : ℤ)
    (τ : M ≃ₛₗ[starRingEnd ℂ] M)
    (hτ : ∀ p,∀ x : D p,τ (x:M)∈D (k-p)) (z : ℂˣ) (x : M) :
    τ (realAction D hD k z x)=realAction D hD k z (τ x) := by
  have he : τ.toAddMonoidHom.comp (realAction D hD k z).toAddMonoidHom =
      (realAction D hD k z).toAddMonoidHom.comp τ.toAddMonoidHom := by
    apply add_ext D hD
    intro p v
    change τ (realAction D hD k z v)=realAction D hD k z (τ (v:M))
    rw [realAction_apply,map_smulₛₗ]
    rw [realAction_apply D hD k (k-p) z ⟨τ (v:M),hτ p v⟩]
    simp only [starRingEnd_apply,star_mul,star_zpow₀,star_star,
      show k-(k-p)=p by omega]
  exact congrArg (fun t => t x) he

/-- The genuine inclusion of nonzero real scalars in the real points of the torus. -/
def realScalarEmbedding : ℝˣ →* ℂˣ := Units.map (algebraMap ℝ ℂ).toMonoidHom

/-- Restriction to real scalars has inverse weight `-k`; positivity is not needed. -/
theorem realAction_real_scalar (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D)
    (k : ℤ) (r : ℝˣ) :
    (realAction D hD k (realScalarEmbedding r)).toLinearMap =
      ((realScalarEmbedding r : ℂˣ):ℂ)^(-k) • LinearMap.id := by
  apply linear_ext D hD
  intro p x
  change realAction D hD k (realScalarEmbedding r) x = _
  rw [realAction_apply]
  have hs : star ((realScalarEmbedding r : ℂˣ):ℂ)=((realScalarEmbedding r : ℂˣ):ℂ) := by
    simp [realScalarEmbedding]
  rw [hs,← zpow_add₀ (Units.ne_zero (realScalarEmbedding r))]
  have hi : -p + -(k-p) = -k := by omega
  simp only [hi,LinearMap.smul_apply,LinearMap.id_apply]

def imaginaryUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- Under Definition 2.6's inverse characters, `-i`, rather than `i`, gives (II-7). -/
theorem realAction_minus_i (D : ℤ → Submodule ℂ M) (hD : DirectSum.IsInternal D) (k : ℤ) :
    (realAction D hD k imaginaryUnit⁻¹).toLinearMap =
      diagonal D hD (fun p => Complex.I^(p-(k-p))) := by
  apply linear_ext D hD
  intro p x
  change realAction D hD k imaginaryUnit⁻¹ x = _
  rw [realAction_apply,diagonal_apply]
  change ((Complex.I⁻¹)^(-p)*(star Complex.I⁻¹)^(-(k-p))) • (x:M) = _
  have hs : star (Complex.I⁻¹)=Complex.I := by
    rw [Complex.inv_I,star_neg,show star Complex.I = -Complex.I from Complex.conj_I,neg_neg]
  rw [hs,inv_zpow,← zpow_neg,neg_neg,← zpow_add₀ Complex.I_ne_zero]
  congr 1
end HodgeTorus

namespace PureHodgeStructure
open Complexification
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {k : ℤ}

/-- Actual real points of the Deligne torus acting on the true rational complexification. -/
def hodgeTorusAction (H : PureHodgeStructure V k) : ℂˣ →* (Carrier V ≃ₗ[ℂ] Carrier V) :=
  HodgeTorus.realAction (fun p => H.component p (k-p)) H.components_isInternal k


/-- The actual complex-points representation retains the source inverse-character convention. -/
def complexHodgeTorusAction (H : PureHodgeStructure V k) :
    (ℂˣ × ℂˣ) →* (Carrier V ≃ₗ[ℂ] Carrier V) :=
  HodgeTorus.complexAction (fun p => H.component p (k-p)) H.components_isInternal k

theorem complexHodgeTorusAction_component (H : PureHodgeStructure V k)
    (z : ℂˣ × ℂˣ) (p : ℤ) (x : H.component p (k-p)) :
    H.complexHodgeTorusAction z x =
      ((z.1:ℂ)^(-p)*(z.2:ℂ)^(-(k-p))) • (x : Carrier V) :=
  HodgeTorus.complexAction_apply (fun r => H.component r (k-r)) H.components_isInternal k p z x
/-- The inverse source characters on genuine Hodge components. -/
theorem hodgeTorusAction_component (H : PureHodgeStructure V k) (z : ℂˣ) (p : ℤ)
    (x : H.component p (k-p)) : H.hodgeTorusAction z x =
      ((z:ℂ)^(-p)*(star (z:ℂ))^(-(k-p))) • (x : Carrier V) :=
  HodgeTorus.realAction_apply (fun r => H.component r (k-r)) H.components_isInternal k p z x

theorem hodgeTorusAction_conjugation (H : PureHodgeStructure V k) (z : ℂˣ) (x : Carrier V) :
    conj (H.hodgeTorusAction z x)=H.hodgeTorusAction z (conj x) := by
  apply HodgeTorus.realAction_conjugation
  intro p v
  rw [show k-(k-p)=p by omega,← H.conj_component p (k-p),mem_conjSubmodule,conj_conj]
  exact v.property

theorem hodgeTorusAction_real_scalar (H : PureHodgeStructure V k) (r : ℝˣ) :
    (H.hodgeTorusAction (HodgeTorus.realScalarEmbedding r)).toLinearMap =
      ((HodgeTorus.realScalarEmbedding r : ℂˣ):ℂ)^(-k) • LinearMap.id :=
  HodgeTorus.realAction_real_scalar _ _ k r

/-- The actual source convention gives the established Weil equivalence at `-i`. -/
theorem hodgeTorusAction_minus_i (H : PureHodgeStructure V k) :
    H.hodgeTorusAction HodgeTorus.imaginaryUnit⁻¹ = H.weilEquiv := by
  apply LinearEquiv.toLinearMap_injective
  rw [hodgeTorusAction,HodgeTorus.realAction_minus_i]
  apply H.linearMap_ext_components
  intro p x
  simp only [LinearEquiv.coe_coe]
  rw [HodgeTorus.diagonal_apply,H.weilEquiv_apply,H.weilOperator_apply]

/-- At `i` the inverse-character source convention gives the inverse Weil operator. -/
theorem hodgeTorusAction_i (H : PureHodgeStructure V k) :
    H.hodgeTorusAction HodgeTorus.imaginaryUnit = H.weilEquiv.symm := by
  have hh := congrArg Inv.inv H.hodgeTorusAction_minus_i
  change H.hodgeTorusAction HodgeTorus.imaginaryUnit = H.weilEquiv⁻¹
  simpa only [map_inv,inv_inv] using hh
end PureHodgeStructure
end CodexAIGC.MixedHodge