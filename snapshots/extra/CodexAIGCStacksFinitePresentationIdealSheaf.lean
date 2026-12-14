import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.FinitePresentation

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentationPoint.lean
SHA-256 889f1fdcd77df114c16f785079326b6d6c33f7fb4675729964f556e8407dd2b1
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/FittingIdeals.lean
SHA-256 4c2b57a523d44c1ad155530fbbae5d0159f5696028e6be3bc9f48624d9a00e84
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Flatness/BlowingUp/FiniteTypeIdealSheaf.lean
SHA-256 8c0d99d2abac21826af67b112015e13c21485dc6ba4fc161455e92be8a354f6b
-/

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes is of finite presentation at `x` if it induces a
ring map of finite presentation on some affine neighbourhood of `x` mapping
into an affine open of the target. -/
abbrev FinitePresentationAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∃ (V : S.affineOpens) (U : X.affineOpens) (_ : x ∈ U.1) (e : U.1 ≤ f ⁻¹ᵁ V.1),
    (f.appLE V U e).hom.FinitePresentation

/-- A morphism of schemes is of finite presentation if it is locally of finite
presentation, quasi-compact, and quasi-separated. -/
abbrev FinitePresentation {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f

/-- The three constituent properties define a morphism of finite presentation. -/
lemma FinitePresentation.mk {X S : Scheme.{u}} {f : X ⟶ S}
    (hlfp : LocallyOfFinitePresentation f) (hqc : QuasiCompact f)
    (hqs : QuasiSeparated f) : FinitePresentation f :=
  ⟨hlfp, hqc, hqs⟩

/-- A morphism of finite presentation is locally of finite presentation. -/
lemma FinitePresentation.locallyOfFinitePresentation {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : FinitePresentation f) : LocallyOfFinitePresentation f := hf.1

/-- A morphism of finite presentation is quasi-compact. -/
lemma FinitePresentation.quasiCompact {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : FinitePresentation f) : QuasiCompact f := hf.2.1

/-- A morphism of finite presentation is quasi-separated. -/
lemma FinitePresentation.quasiSeparated {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : FinitePresentation f) : QuasiSeparated f := hf.2.2

/-- **Finite presentation is stable under base change.** Each of the three constituents of
`AlgebraicGeometry.FinitePresentation` is: local finite presentation by Mathlib's
`AlgebraicGeometry.locallyOfFinitePresentation_isStableUnderBaseChange`, and quasi-compactness
and quasi-separatedness by Mathlib's `MorphismProperty.IsStableUnderBaseChange` instances. -/
theorem finitePresentation_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun _ _ f => FinitePresentation f : MorphismProperty Scheme.{u}) where
  of_isPullback sq hg :=
    ⟨MorphismProperty.of_isPullback sq hg.1, MorphismProperty.of_isPullback sq hg.2.1,
      MorphismProperty.of_isPullback sq hg.2.2⟩

/-- A quasi-coherent ideal sheaf is of finite type when its ideal on every affine
open is finitely generated. -/
def Scheme.IdealSheafData.IsFiniteType {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ U, (I.ideal U).FG

/-- The product of two finite type quasi-coherent ideal sheaves is of finite type. -/
theorem Scheme.IdealSheafData.IsFiniteType.mul {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsFiniteType) (hJ : J.IsFiniteType) : (I * J).IsFiniteType := by
  intro U
  simpa only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] using (hI U).mul (hJ U)

/-- The sum of two finite type quasi-coherent ideal sheaves is of finite type. -/
theorem Scheme.IdealSheafData.IsFiniteType.sup {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsFiniteType) (hJ : J.IsFiniteType) : (I ⊔ J).IsFiniteType := fun U =>
  Submodule.FG.sup (hI U) (hJ U)

/-- On an affine open, the ideal cut out by a closed immersion of finite presentation is
finitely generated: it is the kernel of a surjective ring map of finite presentation. -/
theorem fg_ker_ideal_of_finitePresentation {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (hfp : FinitePresentation i) (U : X.affineOpens) :
    (i.ker.ideal U).FG := by
  rw [i.ker_apply U]
  have hsurj : Function.Surjective (i.app U.1).hom := i.app_surjective U.1 U.2
  have : (i.app U.1).hom.FinitePresentation := by
    rw [← Scheme.Hom.appLE_eq_app]
    exact hfp.1.finitePresentation_appLE U.2 (U.2.preimage i) le_rfl
  algebraize [(i.app U.1).hom]
  exact Algebra.FinitePresentation.ker_fG_of_surjective
    (Algebra.ofId Γ(X, U.1) Γ(Z, i ⁻¹ᵁ U.1)) hsurj

/-- The ideal sheaf cut out by a closed immersion of finite presentation is of finite type. -/
theorem isFiniteType_ker_of_finitePresentation {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (hfp : FinitePresentation i) : i.ker.IsFiniteType :=
  fg_ker_ideal_of_finitePresentation i hfp

/-- Conjugating a ring map between sections by the isomorphisms with the global sections of the
open subschemes does not change whether it is of finite presentation. -/
private theorem finitePresentation_topIso_comp_comp_topIso_inv_iff {X Z : Scheme.{u}}
    {U : X.Opens} {W : Z.Opens} (f : Γ(X, U) ⟶ Γ(Z, W)) :
    (U.topIso.hom ≫ f ≫ W.topIso.inv).hom.FinitePresentation ↔ f.hom.FinitePresentation := by
  rw [← Category.assoc]
  exact (RingHom.finitePresentation_respectsIso.cancel_right_isIso _ _).trans
    (RingHom.finitePresentation_respectsIso.cancel_left_isIso _ _)

/-- If a morphism induces a ring map of finite presentation on a pair of affine opens, its
restriction between them is locally of finite presentation. -/
theorem locallyOfFinitePresentation_resLE_of_finitePresentation_appLE {X Z : Scheme.{u}}
    (i : Z ⟶ X) {U : X.Opens} {W : Z.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (h : W ≤ i ⁻¹ᵁ U) (hfp : (i.appLE U W h).hom.FinitePresentation) :
    LocallyOfFinitePresentation (i.resLE U W h) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine W.toScheme := hW
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
  have h2 : (U.topIso.hom ≫ i.appLE U W h ≫ W.topIso.inv).hom.FinitePresentation :=
    (finitePresentation_topIso_comp_comp_topIso_inv_iff _).2 hfp
  simpa [Scheme.Hom.appTop, Scheme.Hom.appLE_eq_app] using h2

/-- A closed immersion whose ideal sheaf is of finite type is locally of finite presentation:
on affine opens it is a surjection with finitely generated kernel. -/
theorem locallyOfFinitePresentation_of_isFiniteType_ker {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (hI : i.ker.IsFiniteType) : LocallyOfFinitePresentation i := by
  refine ⟨fun U hU {V} hV hVU => ?_⟩
  let W := i ⁻¹ᵁ U
  have hfp : (i.appLE U W le_rfl).hom.FinitePresentation := by
    rw [Scheme.Hom.appLE_eq_app]
    exact RingHom.FinitePresentation.of_surjective _ (i.app_surjective U hU)
      (by simpa using hI ⟨U, hU⟩)
  have : LocallyOfFinitePresentation (i.resLE U W le_rfl) :=
    locallyOfFinitePresentation_resLE_of_finitePresentation_appLE i hU (hU.preimage i) le_rfl hfp
  have hcomp : Z.homOfLE hVU ≫ i.resLE U W le_rfl = i.resLE U V hVU := by simp [W]
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have htop := Scheme.Hom.finitePresentation_appTop (Z.homOfLE hVU ≫ i.resLE U W le_rfl)
  rw [hcomp, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top] at htop
  exact (finitePresentation_topIso_comp_comp_topIso_inv_iff _).1 (by simpa using htop)

/-- **[Stacks, Tag 01TV] in the ideal sheaf data idiom.** The closed subscheme cut out by a
quasi-coherent sheaf of ideals is of finite presentation over the ambient scheme if and only if
that sheaf of ideals is of finite type. -/
theorem finitePresentation_subschemeι_iff_isFiniteType {X : Scheme.{u}}
    (I : X.IdealSheafData) : FinitePresentation I.subschemeι ↔ I.IsFiniteType := by
  refine ⟨fun hI U => ?_, fun hI => ⟨?_, inferInstance, inferInstance⟩⟩
  · rw [← I.ker_subschemeι]
    exact fg_ker_ideal_of_finitePresentation I.subschemeι hI U
  · refine locallyOfFinitePresentation_of_isFiniteType_ker I.subschemeι fun U => ?_
    rw [I.ker_subschemeι]
    exact hI U

/-- The closed subscheme cut out by the inverse image of an ideal sheaf of finite presentation
is again of finite presentation: it is the base change of the original one. -/
theorem finitePresentation_comap_subschemeι {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) (hI : FinitePresentation I.subschemeι) :
    FinitePresentation (I.comap f).subschemeι := by
  have : LocallyOfFinitePresentation I.subschemeι := hI.1
  have : QuasiCompact I.subschemeι := hI.2.1
  have : QuasiSeparated I.subschemeι := hI.2.2
  refine ⟨?_, ?_, ?_⟩ <;> rw [← I.comapIso_hom_fst] <;> infer_instance

end AlgebraicGeometry

#print axioms AlgebraicGeometry.FinitePresentation
#print axioms AlgebraicGeometry.finitePresentation_isStableUnderBaseChange
#print axioms AlgebraicGeometry.fg_ker_ideal_of_finitePresentation
#print axioms AlgebraicGeometry.finitePresentation_subschemeι_iff_isFiniteType
#print axioms AlgebraicGeometry.finitePresentation_comap_subschemeι
#print axioms AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType.mul
#print axioms AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType.sup
