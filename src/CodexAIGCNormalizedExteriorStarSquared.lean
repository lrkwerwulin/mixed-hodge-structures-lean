import CodexAIGCNormalizedExteriorStar
import CodexAIGCExteriorComplementSigns

/-! Prepared normalized real Hodge-star basis formula and square. Every
sign is derived from actual exterior multiplication; no square property
is a hypothesis. Actual compilation remains pending. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Module Set
namespace CodexAIGC.MixedHodge.NormalizedExteriorStar
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [LinearOrder ι] {k l : ℕ}

def complementIndex (b : OrthonormalBasis ι ℝ E) (hkl : k+l=finrank ℝ E) :
    powersetCard ι k ≃ powersetCard ι l :=
  (powersetCard.compl (by simpa [finrank_eq_card_basis b.toBasis] using hkl)).symm

omit [FiniteDimensional ℝ E] in
lemma complementIndex_twice (b : OrthonormalBasis ι ℝ E)
    (hkl : k+l=finrank ℝ E) (hlk : l+k=finrank ℝ E)
    (s : powersetCard ι k) :
    complementIndex b hlk (complementIndex b hkl s) = s := by
  apply Subtype.ext
  simp [complementIndex,powersetCard.compl_symm,powersetCard.coe_compl]

lemma star_basis (b : OrthonormalBasis ι ℝ E) (hkl : k+l=finrank ℝ E)
    (s : powersetCard ι k) :
    star b hkl (b.toBasis.exteriorPower k s) =
      powersetCard.sign s • b.toBasis.exteriorPower l (complementIndex b hkl s) := by
  apply (LinearMap.BilinForm.bijective_exteriorPower (innerₗ E) l (inner_bijective b)).injective
  rw [map_zsmul_unit,innerExterior_basis_dual]
  change LinearMap.BilinForm.exteriorPower (innerₗ E) l
      (exteriorPower.hodgeStar (innerₗ E) (inner_bijective b)
        (normalizedVolume b.toBasis) hkl (b.toBasis.exteriorPower k s)) = _
  rw [exteriorPower.exteriorPower_hodgeStar_eq_wedgePairing,
    exteriorPower.wedgePairing_eq_apply_topVector_smul _ _ b.toBasis]
  rw [normalizedVolume_topVector]
  simp only [one_smul]
  change (((b.toBasis.exteriorPower l).dualBasis.reindex (powersetCard.compl _)).groupSMul powersetCard.sign).repr.symm
    ((b.toBasis.exteriorPower k).repr ((b.toBasis.exteriorPower k) s)) = _
  rw [Basis.repr_self]
  rw [Basis.repr_symm_apply, Finsupp.linearCombination_single, one_smul]
  simp only [Basis.groupSMul_apply, Pi.smul_apply', Basis.reindex_apply, complementIndex]

lemma star_squared (b : OrthonormalBasis ι ℝ E)
    (hkl : k+l=finrank ℝ E) (hlk : l+k=finrank ℝ E)
    (x : ⋀[ℝ]^k E) :
    star b hlk (star b hkl x) = (-1 : ℝ)^(k*l) • x := by
  have he : (star b hlk).toLinearMap.comp (star b hkl).toLinearMap =
      (-1 : ℝ)^(k*l) • LinearMap.id := by
    apply (b.toBasis.exteriorPower k).ext
    intro s
    change star b hlk (star b hkl (b.toBasis.exteriorPower k s)) = _
    rw [star_basis,map_zsmul_unit,star_basis,complementIndex_twice]
    have hs := ExteriorGradedSigns.complement_sign_product b.toBasis
      (show k+l=Fintype.card ι by
        simpa [finrank_eq_card_basis b.toBasis] using hkl) s
    simpa only [Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,smul_smul,
      complementIndex,LinearMap.smul_apply,LinearMap.id_apply] using
      congrArg (fun a : ℝ => a • (b.toBasis.exteriorPower k s)) hs
  exact DFunLike.congr_fun he x
end CodexAIGC.MixedHodge.NormalizedExteriorStar







