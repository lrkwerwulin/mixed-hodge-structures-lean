import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
SPDX-License-Identifier: Apache-2.0
The minimal actual-field part of fixed-c496 StacksCore PurelyTranscendental,
with its two elementary algebraic-independence/intermediate-field helpers.
No MvRatFunc carrier or presumed factorisation is introduced.
Source-only: Lean/kernel and printed axioms are pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open IntermediateField

theorem IntermediateField.map_top_of_surjective
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] {f : K →ₐ[k] L} (hf : Function.Surjective f) :
    IntermediateField.map f ⊤ = ⊤ := by
  rwa [← AlgHom.fieldRange_eq_map, AlgHom.fieldRange_eq_top]


theorem AlgebraicIndepOn.image
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {s : Set A}
    (hs : AlgebraicIndepOn R id s) {f : A →ₐ[R] B} (hf : Function.Injective f) :
    AlgebraicIndepOn R id (f '' s) :=
  AlgebraicIndependent.image <| hs.map' hf


class PurelyTranscendental (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop where
  exists_basis (k K) : ∃ s : Set K, AlgebraicIndepOn k id s ∧ adjoin k s = ⊤


namespace PurelyTranscendental

theorem of_algebraicIndependent {k K ι : Type*} [Field k] [Field K] [Algebra k K] {x : ι → K}
    (hx : AlgebraicIndependent k x) (hkx : adjoin k (Set.range x) = ⊤) :
    PurelyTranscendental k K :=
  ⟨Set.range x, .coe_range hx, hkx⟩


end PurelyTranscendental

theorem AlgEquiv.purelyTranscendental {k F E : Type*}
    [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (e : F ≃ₐ[k] E) [PurelyTranscendental k F] : PurelyTranscendental k E := by
  obtain ⟨s, hsi, hsa⟩ := PurelyTranscendental.exists_basis k F
  refine ⟨e '' s, .image hsi (f := e.toAlgHom) e.injective, ?_⟩
  rw [← AlgHom.coe_ofClass, ← adjoin_map, hsa, map_top_of_surjective e.surjective]


#print axioms IntermediateField.map_top_of_surjective
#print axioms AlgebraicIndepOn.image
#print axioms PurelyTranscendental
#print axioms PurelyTranscendental.of_algebraicIndependent
#print axioms AlgEquiv.purelyTranscendental
