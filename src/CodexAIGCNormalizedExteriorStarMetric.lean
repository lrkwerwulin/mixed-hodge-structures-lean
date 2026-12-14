import CodexAIGCNormalizedExteriorStarSquared

/-! Prepared/unverified: metric preservation of the actual normalized real
Hodge star. The metric is the exterior power of the original inner product,
and the sign identities come from genuine integer units. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Module Set
namespace CodexAIGC.MixedHodge.NormalizedExteriorStar
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [LinearOrder ι] {k l : ℕ}

def exteriorMetric (k : ℕ) : LinearMap.BilinForm ℝ (⋀[ℝ]^k E) :=
  LinearMap.BilinForm.exteriorPower (innerₗ E) k

omit [FiniteDimensional ℝ E] in
lemma exteriorMetric_basis (b : OrthonormalBasis ι ℝ E) (k : ℕ)
    (s t : powersetCard ι k) :
    exteriorMetric k (b.toBasis.exteriorPower k s) (b.toBasis.exteriorPower k t) =
      if t = s then 1 else 0 := by
  rw [exteriorMetric, innerExterior_basis_dual, Basis.dualBasis_apply_self]

lemma star_preserves_exteriorMetric (b : OrthonormalBasis ι ℝ E)
    (hkl : k+l=finrank ℝ E) (x y : ⋀[ℝ]^k E) :
    exteriorMetric l (star b hkl x) (star b hkl y) = exteriorMetric k x y := by
  have he : ((exteriorMetric l).compl₂ (star b hkl).toLinearMap).comp
      (star b hkl).toLinearMap = exteriorMetric k := by
    apply (b.toBasis.exteriorPower k).ext
    intro s
    apply (b.toBasis.exteriorPower k).ext
    intro t
    change exteriorMetric l (star b hkl (b.toBasis.exteriorPower k s))
      (star b hkl (b.toBasis.exteriorPower k t)) = _
    rw [star_basis, star_basis]
    simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
      LinearMap.map_smul, LinearMap.smul_apply, exteriorMetric_basis,
      Equiv.apply_eq_iff_eq]
    by_cases h : t = s
    · subst t
      have hs : (powersetCard.sign s : ℤ) * (powersetCard.sign s : ℤ) = 1 := by
        simpa only [Units.val_mul, Units.val_one] using
          congrArg (fun u : ℤˣ => (u : ℤ)) (Int.units_mul_self (powersetCard.sign s))
      have hr : ((powersetCard.sign s : ℤ) : ℝ) *
          ((powersetCard.sign s : ℤ) : ℝ) = 1 := by
        exact_mod_cast hs
      simp only [if_true, smul_eq_mul, mul_one]
      exact hr
    · simp only [if_neg h, smul_eq_mul, mul_zero]
  exact congrArg (fun B : LinearMap.BilinForm ℝ (⋀[ℝ]^k E) => B x y) he
end CodexAIGC.MixedHodge.NormalizedExteriorStar



