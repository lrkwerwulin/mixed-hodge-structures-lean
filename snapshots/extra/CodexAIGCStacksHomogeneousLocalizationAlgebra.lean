import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/RingTheory/HomogeneousLocalization/BaseAlgebra.lean
SHA-256 fcb4ef0f2e7d159cabbff7fe622a5ddd12c07627ed4a36be0a3b5a1e3586778d
-/

noncomputable section

namespace HomogeneousLocalization

universe u v w

variable {ι : Type u} {R : Type v} {A : Type w} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid ι] [DecidableEq ι] {𝒜 : ι → Submodule R A} [GradedRing 𝒜] (x : Submonoid A)

variable {x} in
/-- A degree-zero element is the fraction with that numerator and denominator `1`. -/
@[simp]
theorem val_fromZeroRingHom (f : 𝒜 0) :
    (fromZeroRingHom 𝒜 x f).val = Localization.mk (f : A) 1 := rfl

/-- The `R`-algebra structure on a homogeneous localization of a graded `R`-algebra: the
structure map is the composite `R → 𝒜 0 → HomogeneousLocalization 𝒜 x`, while the scalar action
is Mathlib's `HomogeneousLocalization.instSMul` — the action on numerators — definitionally. -/
instance instAlgebra : Algebra R (HomogeneousLocalization 𝒜 x) where
  toSMul := instSMul x
  algebraMap := (fromZeroRingHom 𝒜 x).comp (algebraMap R (𝒜 0))
  commutes' _ _ := mul_comm _ _
  smul_def' r z := val_injective x <| by
    have h : (((fromZeroRingHom 𝒜 x).comp (algebraMap R (𝒜 0))) r).val =
        algebraMap R (Localization x) r := by
      rw [RingHom.comp_apply, val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap,
        Localization.mk_one_eq_algebraMap, ← IsScalarTower.algebraMap_apply R A (Localization x)]
    rw [val_mul, h, ← Algebra.smul_def]
    exact val_smul x r z

/-- **The `R`-algebra structure is the one induced from the degree-zero part.** The structure map
is the composite of the structure map `R → 𝒜 0` of the graded algebra with the canonical map
`𝒜 0 → HomogeneousLocalization 𝒜 x`, `g ↦ g / 1`. -/
theorem algebraMap_eq_fromZeroRingHom_comp :
    algebraMap R (HomogeneousLocalization 𝒜 x) =
      (fromZeroRingHom 𝒜 x).comp (algebraMap R (𝒜 0)) := rfl

/-- The structure map of a homogeneous localization is compatible with the embedding into the
ordinary localization. -/
@[simp]
theorem val_algebraMap (r : R) :
    (algebraMap R (HomogeneousLocalization 𝒜 x) r).val = algebraMap R (Localization x) r := by
  rw [algebraMap_eq_fromZeroRingHom_comp, RingHom.comp_apply, val_fromZeroRingHom,
    SetLike.GradeZero.coe_algebraMap, Localization.mk_one_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply R A (Localization x)]

/-- The tower `R → HomogeneousLocalization 𝒜 x → Localization x`.

Deliberately **not** an instance: `Stacks.ProjStandardOpenBaseChange.instModuleTwistAway` gives a
submodule of `Localization x` over `HomogeneousLocalization 𝒜 x` its `R`-module structure by
`Module.compHom`, and making this a global instance puts `Submodule.smul` — the restriction of
the `R`-action on `Localization x`, which needs exactly this tower — on the same submodule by a
second path. The two actions agree but not definitionally, and the ambient `R`-action wins
instance search. Supply it with `letI` where it is wanted, or delete that `Module.compHom`
instance in favour of the canonical one and promote this. -/
theorem isScalarTower_localization :
    IsScalarTower R (HomogeneousLocalization 𝒜 x) (Localization x) where
  smul_assoc r z w := by
    change (r • z).val * w = r • (z.val * w)
    rw [val_smul, smul_mul_assoc]

end HomogeneousLocalization

end

#print axioms HomogeneousLocalization.instAlgebra
#print axioms HomogeneousLocalization.val_algebraMap
#print axioms HomogeneousLocalization.isScalarTower_localization
