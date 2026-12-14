/-
Copyright (c) 2026 Kirill Kondrashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash, Kirill Kondrashov
-/

/- Local compatibility backport, prepared/unverified. Upstream head
88f6ad6c80cf7540004461fa870a699b1654a126, PR #43140 dependency.
https://github.com/leanprover-community/mathlib4/pull/43140
Original authors and Apache-2.0 notice retained; bundled license:
CodexAIGC.UpstreamHodgeStar.LICENSE. Shared mathlib pin is unchanged. -/
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import CodexAIGCUpstreamHodgeStarCompat

/-!
# Bilinear forms on exterior powers

The file is a home for results about the bilinear forms on exterior powers of a module.

## Main definitions / results:

* `LinearMap.BilinForm.exteriorPower`: a bilinear form on a module induces a bilinear form on its
  exterior powers.
* `LinearMap.BilinForm.bijective_exteriorPower`: if a module carries a bijective bilinear form,
  the induced bilinear forms on its exterior powers is also bijective.

-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

/- Copyright (c) 2025 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license; see CodexAIGC.UpstreamHodgeStar.LICENSE.
Authors: Sophie Morel, Daniel Morrison.
Additional post-pin perfect-dual-basis API from upstream ExteriorPower/Basis,
head 88f6ad6c80cf7540004461fa870a699b1654a126, retained proof bodies. -/
namespace exteriorPower
open Function Module Set
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma pairingDual_apply_dualBasis_exteriorPower {I : Type*} [LinearOrder I]
    (n : ℕ) (b : Basis I R M) [Finite I] (s : powersetCard I n) :
    pairingDual R M n (b.dualBasis.exteriorPower n s) = (b.exteriorPower n).dualBasis s := by
  simp [basis_coord,ιMultiDual]

lemma pairingDual_eq_dualBasis_constr {I : Type*} [LinearOrder I]
    (n : ℕ) (b : Basis I R M) [Finite I] :
    pairingDual R M n = (b.dualBasis.exteriorPower n).constr R (b.exteriorPower n).dualBasis := by
  set b₁ := b.dualBasis.exteriorPower n
  set b₂ := (b.exteriorPower n).dualBasis
  refine b₁.ext fun s ↦ ?_
  rw [Basis.constr_basis]
  simpa [b₁,b₂] using pairingDual_apply_dualBasis_exteriorPower n b s

lemma bijective_pairingDual (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (n : ℕ) [Module.Free R M] [Module.Finite R M] :
    Bijective (pairingDual R M n) := by
  rcases subsingleton_or_nontrivial R
  · haveI : Subsingleton (⋀[R]^n (Dual R M)) := Module.subsingleton R _
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · classical
    obtain ⟨I,b⟩ := Module.Free.exists_basis R M
    letI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
    haveI : Finite I := Module.Finite.finite_basis b
    let b₁ := b.dualBasis.exteriorPower n
    let b₂ := (b.exteriorPower n).dualBasis
    rw [pairingDual_eq_dualBasis_constr n b]
    refine ⟨b₁.injective_constr_of_linearIndependent b₂.linearIndependent,?_⟩
    rw [←LinearMap.range_eq_top,Basis.constr_range,b₂.span_eq]

end exteriorPower
namespace LinearMap.BilinForm

open Function exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (B : LinearMap.BilinForm R M) (n : ℕ)

/-- A bilinear form on `M` induces a bilinear form on each exterior power. -/
protected def exteriorPower : LinearMap.BilinForm R (⋀[R]^n M) :=
  (pairingDual R M n).comp (map n B)

@[simp] lemma bilinForm_ιMulti_ιMulti (v w : Fin n → M) :
    B.exteriorPower n (ιMulti R n v) (ιMulti R n w) = (Matrix.of fun i j ↦ B (v j) (w i)).det := by
  simp [LinearMap.BilinForm.exteriorPower]

lemma bijective_exteriorPower [Module.Free R M] [Module.Finite R M] (hB : Bijective B) :
    Bijective (B.exteriorPower n) := by
  refine (bijective_pairingDual R M n).comp ⟨?_, ?_⟩
  · exact exteriorPower.map_injective (LinearEquiv.ofBijective _ hB).symm (by ext; simp)
  · exact exteriorPower.map_surjective hB.surjective

end LinearMap.BilinForm




