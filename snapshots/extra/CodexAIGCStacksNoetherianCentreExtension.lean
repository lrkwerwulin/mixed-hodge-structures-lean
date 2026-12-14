import CodexAIGCStacksFinitePresentationIdealSheaf
import Mathlib.AlgebraicGeometry.Noetherian

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleExtension.lean
SHA-256 85f39086759319f817dd2315ba3b0484275f3c0221bf64a35d8d29025e81d296
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace CodexAIGC.Stacks.Blowup

/-- **The closure of the image of the centre avoids `U`.** If the support of `I` is disjoint from
the inverse image of `U` in `V`, then its image in `X` has closure disjoint from `U`: that image
lies in the closed set `X \ U`. -/
private lemma disjoint_closure_image_support {X : Scheme.{u}} (U V : X.Opens)
    (I : V.toScheme.IdealSheafData)
    (h : Disjoint (V.ι ⁻¹ᵁ U : Set V) (I.support : Set V)) :
    Disjoint (U : Set X) (closure (V.ι.base '' (I.support : Set V))) := by
  refine Set.disjoint_left.mpr fun x hxU hxcl ↦ ?_
  have hsub : V.ι.base '' (I.support : Set V) ⊆ (U : Set X)ᶜ := by
    rintro y ⟨z, hz, rfl⟩
    exact fun hyU ↦ (Set.disjoint_left.mp h) (show z ∈ (V.ι ⁻¹ᵁ U : Set V) from hyU) hz
  exact closure_minimal hsub U.2.isClosed_compl hxcl hxU

/-- The ideal of a quasi-coherent ideal sheaf at two affine opens with equal underlying open is
carried to the other by restriction along the equality. -/
private lemma ideal_comap_presheaf_map_eqToHom {X : Scheme.{u}} (I : X.IdealSheafData)
    (A B : X.affineOpens) (h : (A : X.Opens) = (B : X.Opens)) :
    Ideal.comap (X.presheaf.map (eqToHom h).op).hom (I.ideal A) = I.ideal B := by
  obtain rfl : A = B := Subtype.ext h
  simp

/-- **Pushing forward and pulling back along a quasi-compact open immersion is the identity on
ideal sheaves.** On an affine open `U` of the source the pushforward is a contraction along
`𝒪(f(U)) ⟶ 𝒪(U)`, which the inverse image undoes because `f⁻¹(f(U)) = U`. -/
theorem comap_map_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] [QuasiCompact f] (I : X.IdealSheafData) :
    (I.map f).comap f = I := by
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hpre : IsAffineOpen (f ⁻¹ᵁ (f ''ᵁ (U : X.Opens))) := by
    rw [f.preimage_image_eq]; exact U.2
  have hcomp : (CommRingCat.Hom.hom (f.app (f ''ᵁ (U : X.Opens)))).comp
        (CommRingCat.Hom.hom (f.appIso U).inv) =
      (X.presheaf.map (eqToHom (f.preimage_image_eq U)).op).hom := by
    rw [← CommRingCat.hom_comp]
    exact congrArg CommRingCat.Hom.hom (Scheme.Hom.appIso_inv_app f U)
  rw [Scheme.IdealSheafData.ideal_map I f
    ⟨f ''ᵁ (U : X.Opens), U.2.image_of_isOpenImmersion f⟩ hpre, Ideal.comap_comap, hcomp,
    ideal_comap_presheaf_map_eqToHom I ⟨_, hpre⟩ U (f.preimage_image_eq U)]

/-- An ideal sheaf on a locally Noetherian scheme is of finite type. -/
theorem ideal_isFiniteType_of_isLocallyNoetherian {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : I.IsFiniteType := by
  intro U
  letI : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  exact IsNoetherian.noetherian (I.ideal U)

/-- The centre extension of Tag 080M over a locally Noetherian scheme.
The scheme-theoretic image preserves both the restriction and the disjoint support. -/
theorem exists_idealSheafData_comap_eq_of_isLocallyNoetherian {X : Scheme.{u}}
    [IsLocallyNoetherian X] (U V : X.Opens) [QuasiCompact V.ι] (I : V.toScheme.IdealSheafData)
    (hdisj : Disjoint (V.ι ⁻¹ᵁ U : Set V) (I.support : Set V)) :
    ∃ J : X.IdealSheafData, FinitePresentation J.subschemeι ∧
      Disjoint (U : Set X) (J.support : Set X) ∧ J.comap V.ι = I := by
  let J := I.map V.ι
  refine ⟨J, (finitePresentation_subschemeι_iff_isFiniteType J).mpr
    (ideal_isFiniteType_of_isLocallyNoetherian J), ?_, comap_map_of_isOpenImmersion V.ι I⟩
  change Disjoint (U : Set X) ((I.map V.ι).support : Set X)
  rw [Scheme.IdealSheafData.support_map]
  exact disjoint_closure_image_support U V I hdisj

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.comap_map_of_isOpenImmersion
#print axioms CodexAIGC.Stacks.Blowup.ideal_isFiniteType_of_isLocallyNoetherian
#print axioms CodexAIGC.Stacks.Blowup.exists_idealSheafData_comap_eq_of_isLocallyNoetherian
