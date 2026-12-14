import CodexAIGCStacksGenericStalkResidueIso431
import CodexAIGCStacksGenericResidueFieldOfSpec431

/-!
SPDX-License-Identifier: Apache-2.0
Unfrozen source-only actual scheme/model residue comparison draft.
The original objects, actual residue maps, stalks, generic points and scalar squares are retained.
This supplies genuine scheme-side leaves; it does not assume or prove the remaining0552
common nonempty-open isomorphism, and adds no finite-presentation or separatedness premise.
No SourcePlan/Prepared, independent acceptance or native result is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace
universe u
namespace AlgebraicGeometry

private theorem Γevaluation_eqToHom {Z : Scheme.{u}} {a b : Z} (hab : a = b) :
    Z.Γevaluation a ≫ eqToHom (congrArg (fun z => Z.residueField z) hab) =
      Z.Γevaluation b := by
  cases hab
  simp

/-- Two morphisms out of a localization of `R` agree as soon as they agree on `R`. -/

private theorem hom_ext_of_isLocalization {R S T : CommRingCat.{u}} (M : Submonoid R)
    [Algebra R S] [IsLocalization M S] {u v : S ⟶ T}
    (huv : CommRingCat.ofHom (algebraMap R S) ≫ u =
      CommRingCat.ofHom (algebraMap R S) ≫ v) :
    u = v :=
  CommRingCat.hom_ext (IsLocalization.ringHom_ext M
    (by simpa using congrArg CommRingCat.Hom.hom huv))

/-- **The compatibility square of Stacks Tag 0552, over an affine base, checked on global
sections.** Let `sX : X ⟶ Spec R` and `sY : Y ⟶ Spec R` with `R` a domain, let `x` and `y` be
points with the same image, that image being the generic point of `Spec R`, and let `g` be a
morphism of the residue fields at `x` and `y`. If the two composites out of the global sections
of `Spec R` agree, then `g` commutes with the residue field maps of `sX` and `sY`. -/

theorem residueFieldMap_comp_eq_of_appTop {R : CommRingCat.{u}} [IsDomain R] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec R) (sY : Y ⟶ Spec R) {x : X} {y : Y}
    (h : sX x = sY y) (hy : sY y = genericPoint (Spec R))
    (g : X.residueField x ⟶ Y.residueField y)
    (hglobal : sX.appTop ≫ X.Γevaluation x ≫ g = sY.appTop ≫ Y.Γevaluation y) :
    h ▸ (sX.residueFieldMap x ≫ g) = sY.residueFieldMap y := by
  rw [cast_residueField_hom h]
  let _ := specResidueFieldAlgebra R (sY y)
  have _ : IsLocalization (nonZeroDivisors R) ((Spec R).residueField (sY y)) :=
    isFractionRing_specResidueField R (sY y) hy
  have hR : (Spec R).Γevaluation (sY y) ≫ sY.residueFieldMap y =
      sY.appTop ≫ Y.Γevaluation y := Scheme.Γevaluation_naturality sY y
  have hL : (Spec R).Γevaluation (sY y) ≫
      (eqToHom (congrArg (fun z => (Spec R).residueField z) h.symm) ≫
        sX.residueFieldMap x ≫ g) = sX.appTop ≫ X.Γevaluation x ≫ g := by
    rw [← Category.assoc, Γevaluation_eqToHom h.symm, ← Category.assoc,
      Scheme.Γevaluation_naturality, Category.assoc]
  have key := hL.trans (hglobal.trans hR.symm)
  refine hom_ext_of_isLocalization (nonZeroDivisors R) ?_
  have halg : CommRingCat.ofHom (algebraMap R ((Spec R).residueField (sY y))) =
      (Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation (sY y) := rfl
  rw [halg]
  simp only [Category.assoc]
  rw [key]

/-- **Stacks Project, Tag 0552** over an affine base, with the compatibility of the residue
field isomorphism checked on global sections: two integral schemes locally of finite type over
the spectrum of a domain, whose generic points both lie over the generic point of the base and
whose residue fields there are isomorphic compatibly with the global sections, have isomorphic
nonempty open subschemes over the base. -/

end AlgebraicGeometry
end

#print axioms AlgebraicGeometry.residueFieldMap_comp_eq_of_appTop
