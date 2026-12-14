/-
Copyright (c) 2026 Kirill Kondrashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kirill Kondrashov, Oliver Nash
-/

/- Local compatibility backport, prepared/unverified. Upstream PR #43140,
head 88f6ad6c80cf7540004461fa870a699b1654a126.
https://github.com/leanprover-community/mathlib4/pull/43140
Original authors and Apache-2.0 notice retained; bundled license:
CodexAIGC.UpstreamHodgeStar.LICENSE. Shared mathlib pin is unchanged. -/
import CodexAIGCUpstreamExteriorBilinForm
import CodexAIGCUpstreamExteriorWedgePairing

/-!
# Hodge star on exterior powers

This file contains a definition of the Hodge star on exterior powers.

## Main definitions / results:
 * `exteriorPower.hodgeStar`: the Hodge star on exterior powers associated to a choice of bilinear
   form and volume element.

## TODO

* Add API to obviate the need to supply the volume element in the presence of `Module.Oriented`.
* Prove
  + `Δ * B.exteriorPower l (hodgeStar B hB vol hkl x) (hodgeStar B hB vol hkl y) =
      B.exteriorPower k x y`
  + `Δ • hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x) = (-1 : R) ^ (k * l) • x`
  where `Δ := B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1)`
* Develop further theory in the common case that the determinant identity:
  `B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) = 1`
  holds.

-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace exteriorPower

open Function Module

variable {R M : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
  (B : LinearMap.BilinForm R M) (hB : Bijective B)
  (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
  {k l : ℕ} (hkl : k + l = finrank R M)

/-- The Hodge star associated to `B` and `vol`. -/
@[simps!]
def hodgeStar :
    ⋀[R]^k M ≃ₗ[R] ⋀[R]^l M :=
  letI e : ⋀[R]^l M ≃ₗ[R] Dual R (⋀[R]^l M) := .ofBijective _ (B.bijective_exteriorPower l hB)
  (wedgePairing vol hkl).toPerfPair.trans e.symm

lemma exteriorPower_hodgeStar_eq_wedgePairing (x : ⋀[R]^k M) :
    B.exteriorPower l (hodgeStar B hB vol hkl x) = wedgePairing vol hkl x := by
  simp

end exteriorPower

