import CodexAIGCSl2UpperDerivativeFromLower
import CodexAIGCConjugationDerivativeBracket
import CodexAIGCGaussDerivativeBracket
import CodexAIGCSl2Representation

/-! The differential Lie homomorphism is derived from an actual group
representation and derivatives only along the lower and Cartan curves.
The upper derivative and all three brackets are conclusions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
open PolynomialModel
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem groupDifferentialRelations (ρ : RealSl2Group →* Module.End ℝ V)
    (E H : Module.End ℝ V)
    (hE : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (lowerUnipotent t) x) (E x) 0)
    (hH : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (cartanGroupCurve t) x) (H x) 0) :
    BookRelations E (upperDerivativeFromLower ρ E) H := by
  let φ := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  let ϱ : RealSl2Group →* (V →L[ℝ] V) := φ.toMonoidHom.comp ρ
  let U : ℝ → V →L[ℝ] V := fun t => ϱ (lowerUnipotent t)
  let T : ℝ → V →L[ℝ] V := fun t => ϱ (upperUnipotent t)
  let R : ℝ → V →L[ℝ] V := fun t => ϱ (cartanGroupCurve t)
  let Ec := φ E
  let Fc := φ (upperDerivativeFromLower ρ E)
  let Hc := φ H
  have hUone : U 0 = 1 := by simp [U]
  have hTone : T 0 = 1 := by simp [T]
  have hRone : R 0 = 1 := by simp [R]
  have hUadd : ∀ s t, U (s + t) = U s * U t := by
    intro s t; simp only [U, lowerUnipotent_add, map_mul]
  have hUpoint : ∀ x : V, HasDerivAt (fun t : ℝ => U t x) (Ec x) 0 := by
    intro x; exact hE x
  have hTpoint : ∀ x : V, HasDerivAt (fun t : ℝ => T t x) (Fc x) 0 := by
    intro x; exact upper_hasDerivAt_of_lower ρ E hE x
  have hRpoint : ∀ x : V, HasDerivAt (fun t : ℝ => R t x) (Hc x) 0 := by
    intro x; exact hH x
  have hU : ∀ s, HasDerivAt U (Ec * U s) s :=
    oneParameter_operator_hasDerivAt U hUadd Ec hUpoint
  have hU0 : HasDerivAt U Ec 0 := hasDerivAt_operator_of_pointwise U Ec 0 hUpoint
  have hT0 : HasDerivAt T Fc 0 := hasDerivAt_operator_of_pointwise T Fc 0 hTpoint
  have hR0 : HasDerivAt R Hc 0 := hasDerivAt_operator_of_pointwise R Hc 0 hRpoint
  have hHE : Hc * Ec - Ec * Hc = (2 : ℝ) • Ec := by
    apply bracket_of_exponential_conjugation R U Hc Ec 2 hRone hU0 hR0
    intro s t
    change ϱ (cartanGroupCurve t) * ϱ (lowerUnipotent s) = _
    rw [← map_mul, cartan_lower_relation, map_mul]
  have hHF : Hc * Fc - Fc * Hc = (-2 : ℝ) • Fc := by
    apply bracket_of_exponential_conjugation R T Hc Fc (-2) hRone hT0 hR0
    intro s t
    change ϱ (cartanGroupCurve t) * ϱ (upperUnipotent s) = _
    rw [← map_mul, cartan_upper_relation, map_mul]
  have hEF : Ec * Fc - Fc * Ec = Hc := by
    apply bracket_of_gauss_relation U T R Ec Fc Hc hUone hTone hRone hU hT0 hR0
    intro s t hq
    have hm := lower_upper_gauss_relation s t (ne_of_gt hq)
    rw [diagonalSl2_inv_eq_cartan_log _ hq] at hm
    simpa only [U, T, R, map_mul] using congrArg ϱ hm
  constructor
  · apply φ.injective
    change φ (E * upperDerivativeFromLower ρ E - upperDerivativeFromLower ρ E * E) = φ H
    simpa only [map_sub, map_mul] using hEF
  · apply φ.injective
    change φ (E * H - H * E) = φ (-(2 • E))
    simp only [map_sub, map_mul, map_neg, map_nsmul]
    simpa only [neg_sub, two_smul ℝ, two_nsmul, Ec, Hc] using congrArg Neg.neg hHE
  · apply φ.injective
    change φ (upperDerivativeFromLower ρ E * H - H * upperDerivativeFromLower ρ E) =
      φ (2 • upperDerivativeFromLower ρ E)
    simp only [map_sub, map_mul, map_nsmul]
    simpa only [neg_sub, neg_smul, neg_neg, two_smul ℝ, two_nsmul, Fc, Hc] using congrArg Neg.neg hHF

def groupDifferentialLieHom (ρ : RealSl2Group →* Module.End ℝ V)
    (E H : Module.End ℝ V)
    (hE : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (lowerUnipotent t) x) (E x) 0)
    (hH : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (cartanGroupCurve t) x) (H x) 0) :
    RealSl2 →ₗ⁅ℝ⁆ Module.End ℝ V := (groupDifferentialRelations ρ E H hE hH).toLieHom

@[simp] theorem groupDifferentialLieHom_ell (ρ : RealSl2Group →* Module.End ℝ V)
    (E H : Module.End ℝ V) (hE hH) : groupDifferentialLieHom ρ E H hE hH ell = E :=
  (groupDifferentialRelations ρ E H hE hH).toLieHom_ell

@[simp] theorem groupDifferentialLieHom_lambda (ρ : RealSl2Group →* Module.End ℝ V)
    (E H : Module.End ℝ V) (hE hH) :
    groupDifferentialLieHom ρ E H hE hH lambda = upperDerivativeFromLower ρ E :=
  (groupDifferentialRelations ρ E H hE hH).toLieHom_lambda

@[simp] theorem groupDifferentialLieHom_b (ρ : RealSl2Group →* Module.End ℝ V)
    (E H : Module.End ℝ V) (hE hH) : groupDifferentialLieHom ρ E H hE hH b = H :=
  (groupDifferentialRelations ρ E H hE hH).toLieHom_b

end CodexAIGC.MixedHodge.Sl2Lefschetz
