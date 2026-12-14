import CodexAIGCUpstreamExteriorHodgeStar

/-! Prepared/unverified: actual Hodge-star dependence on the top volume.
The supplied equality compares the two given volume trivialisations;
no assertion about either star is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Module
namespace CodexAIGC.MixedHodge.ExteriorStarVolumeChange
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Free R M] {k l : ℕ}

omit [Module.Finite R M] [Module.Free R M] in
private lemma volume_cast_scale {a b : ℕ}
    (h : a = b) (f g : ⋀[R]^b M →ₗ[R] R) (c : R)
    (hf : ∀ z, g z = c * f z) (z : ⋀[R]^a M) :
    (h ▸ g) z = c * (h ▸ f) z := by
  subst b
  exact hf z
lemma hodgeStar_volume_scale (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B)
    (vol vol' : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k+l=finrank R M) (c : R)
    (hvol : ∀ z, vol' z = c * vol z) (x : ⋀[R]^k M) :
    exteriorPower.hodgeStar B hB vol' hkl x =
      c • exteriorPower.hodgeStar B hB vol hkl x := by
  apply (LinearMap.BilinForm.bijective_exteriorPower B l hB).injective
  rw [map_smul, exteriorPower.exteriorPower_hodgeStar_eq_wedgePairing,
    exteriorPower.exteriorPower_hodgeStar_eq_wedgePairing]
  apply LinearMap.ext
  intro y
  simp only [exteriorPower.wedgePairing, LinearMap.compr₂_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact volume_cast_scale hkl vol.toLinearMap vol'.toLinearMap c hvol _

lemma hodgeStar_volume_neg (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B)
    (vol vol' : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k+l=finrank R M)
    (hvol : ∀ z, vol' z = -vol z) (x : ⋀[R]^k M) :
    exteriorPower.hodgeStar B hB vol' hkl x =
      -exteriorPower.hodgeStar B hB vol hkl x := by
  have hs := hodgeStar_volume_scale B hB vol vol' hkl (-1 : R)
    (fun z => by simpa only [neg_one_mul] using hvol z) x
  refine hs.trans ?_
  apply Subtype.ext
  change (-1 : R) • (exteriorPower.hodgeStar B hB vol hkl x : ExteriorAlgebra R M) =
    -(exteriorPower.hodgeStar B hB vol hkl x : ExteriorAlgebra R M)
  exact neg_one_smul R _
end CodexAIGC.MixedHodge.ExteriorStarVolumeChange




