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

theorem Γevaluation_comp_specMap_appTop {R S : CommRingCat.{u}} (f : R ⟶ S) (s : Spec S) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Spec S).Γevaluation s =
      f ≫ (Scheme.ΓSpecIso S).inv ≫ (Spec S).Γevaluation s := by
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

/-- **The residue field isomorphism of Step D of Stacks Tag 0559, with its global-sections
equation.** Let `S` be a domain, let `X` be an integral scheme over `Spec R` and suppose the
residue field of `X` at its generic point is a field of fractions of `S`, compatibly with the
structure morphism of `X`. Then that residue field is isomorphic to the residue field of
`Spec S` at its generic point, by an isomorphism satisfying the single global-sections equation
required by
`AlgebraicGeometry.exists_nonempty_open_iso_of_residueFieldIso_of_appTop`. -/

theorem exists_residueFieldIso_appTop_of_isFractionRing {R S : CommRingCat.{u}} [IsDomain S]
    (f : R ⟶ S) {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec R)
    [Algebra S (X.residueField (genericPoint X))]
    (hfrac : IsFractionRing S (X.residueField (genericPoint X)))
    (hcompat : f ≫ CommRingCat.ofHom (algebraMap S (X.residueField (genericPoint X))) =
      (Scheme.ΓSpecIso R).inv ≫ sX.appTop ≫ X.Γevaluation (genericPoint X)) :
    ∃ e : X.residueField (genericPoint X) ≅ (Spec S).residueField (genericPoint (Spec S)),
      sX.appTop ≫ X.Γevaluation (genericPoint X) ≫ e.hom =
        (Spec.map f).appTop ≫ (Spec S).Γevaluation (genericPoint (Spec S)) := by
  let _ := specResidueFieldAlgebra S (genericPoint (Spec S))
  have _ : IsLocalization (nonZeroDivisors S)
      ((Spec S).residueField (genericPoint (Spec S))) :=
    isFractionRing_specResidueField_genericPoint S
  have _ : IsLocalization (nonZeroDivisors S) (X.residueField (genericPoint X)) := hfrac
  let ε : X.residueField (genericPoint X) ≃ₐ[S]
      (Spec S).residueField (genericPoint (Spec S)) :=
    IsLocalization.algEquiv (nonZeroDivisors S) _ _
  have key : ((Scheme.ΓSpecIso R).inv ≫ sX.appTop ≫ X.Γevaluation (genericPoint X)) ≫
      (ε.toRingEquiv.toCommRingCatIso (R := X.residueField (genericPoint X))
        (S := (Spec S).residueField (genericPoint (Spec S)))).hom =
      f ≫ (Scheme.ΓSpecIso S).inv ≫ (Spec S).Γevaluation (genericPoint (Spec S)) := by
    rw [← hcompat, Category.assoc]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => ε.commutes x)
  refine ⟨ε.toRingEquiv.toCommRingCatIso (R := X.residueField (genericPoint X))
    (S := (Spec S).residueField (genericPoint (Spec S))), ?_⟩
  rw [← Iso.cancel_iso_inv_left (Scheme.ΓSpecIso R), Γevaluation_comp_specMap_appTop]
  simpa using key


end AlgebraicGeometry
end

#print axioms AlgebraicGeometry.Γevaluation_comp_specMap_appTop
#print axioms AlgebraicGeometry.exists_residueFieldIso_appTop_of_isFractionRing
