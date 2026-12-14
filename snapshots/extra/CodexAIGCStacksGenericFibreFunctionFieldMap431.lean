import CodexAIGCStacksGenericResidueFieldOfSpec431
/-!
SPDX-License-Identifier: Apache-2.0
Source-only unfrozen draft; no kernel, native or independent-acceptance claim.
All five original declarations and proof bodies are retained. Only the external sga citation attribute is omitted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat TopologicalSpace
open scoped TensorProduct
universe u

namespace AlgebraicGeometry

/-- The residue field map of `f` at `x`, with the point of the target presented as a point `y`
equal to `f x`. -/
noncomputable def Scheme.Hom.residueFieldMapOfEq {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} {y : Y}
    (hy : f x = y) : Y.residueField y ⟶ X.residueField x :=
  (Y.residueFieldCongr hy).inv ≫ f.residueFieldMap x

/-- For the equality `f x = f x`, `residueFieldMapOfEq` is the residue field map of `f` at `x`. -/
@[simp]
theorem Scheme.Hom.residueFieldMapOfEq_rfl {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    f.residueFieldMapOfEq (rfl : f x = f x) = f.residueFieldMap x := by
  simp [Scheme.Hom.residueFieldMapOfEq]

/-- The algebra structure on the residue field of `X` at `x` over the residue field of `Y` at a
point `y` equal to `f x`. -/
noncomputable abbrev residueFieldAlgebraOfEq {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} {y : Y}
    (hy : f x = y) : Algebra (Y.residueField y) (X.residueField x) :=
  (f.residueFieldMapOfEq hy).hom.toAlgebra

/-- **The compatibility square of Step B of Stacks Tag 0559.** The canonical map of `R` into the
residue field of `Spec R` at a point `s`, followed by the residue field map of `f : X ⟶ Spec R`
at a point `x` with `f x = s`, is the canonical map of `R` into the residue field of `X` at
`x`. -/
theorem algebraMap_comp_residueFieldMapOfEq (R : CommRingCat.{u}) {X : Scheme.{u}}
    (f : X ⟶ Spec R) {x : X} {s : Spec R} (hs : f x = s) :
    letI := specResidueFieldAlgebra R s
    CommRingCat.ofHom (algebraMap R ((Spec R).residueField s)) ≫ f.residueFieldMapOfEq hs =
      (Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.Γevaluation x := by
  subst hs
  change ((Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation (f x)) ≫ f.residueFieldMapOfEq rfl = _
  rw [Scheme.Hom.residueFieldMapOfEq_rfl, Category.assoc, Scheme.Γevaluation_naturality f x]

/-- The tower `R ⟶ κ(s) ⟶ κ(x)` defined by the canonical maps, for `f : X ⟶ Spec R` and a point
`s` of `Spec R` equal to `f x`. -/
theorem isScalarTower_specResidueField (R : CommRingCat.{u}) {X : Scheme.{u}} (f : X ⟶ Spec R)
    {x : X} {s : Spec R} (hs : f x = s) :
    letI := specResidueFieldAlgebra R s
    letI := residueFieldAlgebraOfEq f hs
    letI : Algebra R (X.residueField x) :=
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    IsScalarTower R ((Spec R).residueField s) (X.residueField x) := by
  let := specResidueFieldAlgebra R s
  let := residueFieldAlgebraOfEq f hs
  let : Algebra R (X.residueField x) :=
    ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  refine IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ ?_)
  exact congrArg (fun φ : R ⟶ X.residueField x ↦ φ.hom r)
    (algebraMap_comp_residueFieldMapOfEq R f hs).symm


end AlgebraicGeometry

#print axioms AlgebraicGeometry.Scheme.Hom.residueFieldMapOfEq
#print axioms AlgebraicGeometry.Scheme.Hom.residueFieldMapOfEq_rfl
#print axioms AlgebraicGeometry.residueFieldAlgebraOfEq
#print axioms AlgebraicGeometry.algebraMap_comp_residueFieldMapOfEq
#print axioms AlgebraicGeometry.isScalarTower_specResidueField
