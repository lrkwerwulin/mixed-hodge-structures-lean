import CodexAIGCStacksBlowupClassifyingGluing
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Noetherian

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Flatness/ExtendingFromOpen/OpenImmersion.lean
SHA-256 ecc593be9cb3badc533e9e3cf52cf5a4fab77caf59c5e29746e7c8115e116c13
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace CodexAIGC.Stacks.Blowup

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [Flat f]
  (U : S.Opens) [QuasiCompact U.ι] [IsSchemeTheoreticallyDominant U.ι]
  [IsIso (f ∣_ U)]

include U

/-- A flat separated morphism that is an isomorphism over the given dense
open has equal projections from its self pullback. -/
theorem mono_of_isIso_morphismRestrict : Mono f := by
  let a := pullback.fst f f
  let b := pullback.snd f f
  let p := a ≫ f
  letI : Flat p := by dsimp only [p, a]; infer_instance
  have hdom : IsSchemeTheoreticallyDominant ((p ⁻¹ᵁ U).ι) :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict p U)
  have h : a = b := eq_of_comp_eq f (V := U) (f := p) hdom a b rfl (pullback.condition.symm)
  constructor
  intro T l r hlr
  have he := congrArg (fun k => pullback.lift l r hlr ≫ k) h
  simpa only [a, b, pullback.lift_fst, pullback.lift_snd] using he

/-- The finite presentation case of Stacks 081M. -/
theorem isOpenImmersion_of_isIso_morphismRestrict [LocallyOfFinitePresentation f] :
    IsOpenImmersion f := by
  letI : Mono f := mono_of_isIso_morphismRestrict f U
  exact IsOpenImmersion.of_flat_of_mono f

/-- Over a locally Noetherian base, local finite type suffices for Stacks 081M. -/
theorem isOpenImmersion_of_isIso_morphismRestrict_of_isLocallyNoetherian
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] : IsOpenImmersion f :=
  isOpenImmersion_of_isIso_morphismRestrict f U

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.mono_of_isIso_morphismRestrict
#print axioms CodexAIGC.Stacks.Blowup.isOpenImmersion_of_isIso_morphismRestrict
#print axioms CodexAIGC.Stacks.Blowup.isOpenImmersion_of_isIso_morphismRestrict_of_isLocallyNoetherian
