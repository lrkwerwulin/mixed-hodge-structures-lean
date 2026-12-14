import CodexAIGCStacksIdealSheafComap

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Scheme/IdealSheafComapMul.lean
SHA-256 a5134b8531adbcd95a357fac413b4971d3da7c2102eb18ca686e373ce932a052
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/DivisorFlatPullback/Basic.lean
SHA-256 66d71a3140ef8bc586b6c5ea39fa67508a6c95e0c79279f2e83dc5e556c0f2b7
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace CodexAIGC.Stacks.IdealSheaf

variable {X Y : Scheme.{u}}

/-- On compatible affine opens, the inverse image is extension of the
ideal by the corresponding coordinate ring homomorphism. -/
theorem ideal_comap_appLE (I : X.IdealSheafData) (f : Y ⟶ X)
    (U : X.affineOpens) (V : Y.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U.1) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U.1 V.1 e).hom := by
  let g := f.resLE U.1 V.1 e
  letI : IsAffine U.1.toScheme := U.2
  letI : IsAffine V.1.toScheme := V.2
  have hgtop : g.appTop = U.1.topIso.hom ≫ f.appLE U.1 V.1 e ≫ V.1.topIso.inv := by
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
  have hcomap : (I.comap U.1.ι).comap g = (I.comap f).comap V.1.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    rw [show g ≫ U.1.ι = V.1.ι ≫ f from Scheme.Hom.resLE_comp_ι f e]
  apply ideal_map_hom_injective V.1.topIso.symm
  change Ideal.map V.1.topIso.inv.hom ((I.comap f).ideal V) =
    Ideal.map V.1.topIso.inv.hom ((I.ideal U).map (f.appLE U.1 V.1 e).hom)
  rw [← ideal_comap_ι_top (I.comap f) V.2 (isAffineOpen_top V.1.toScheme), ← hcomap,
    ideal_comap_top_of_isAffine (I.comap U.1.ι) g,
    ideal_comap_ι_top I U.2 (isAffineOpen_top U.1.toScheme),
    Ideal.map_map, ← CommRingCat.hom_comp, hgtop, Iso.inv_hom_id_assoc,
    CommRingCat.hom_comp, ← Ideal.map_map]

/-- The scheme-theoretic inverse image of a product of ideal sheaves is
the product of their inverse images. -/
theorem comap_mul (I J : X.IdealSheafData) (f : Y ⟶ X) :
    (I * J).comap f = I.comap f * J.comap f := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {p : X.affineOpens × Y.affineOpens // p.2.1 ≤ f ⁻¹ᵁ p.1.1})
    (fun p => p.1.2) (top_le_iff.mp fun y _ => ?_) ?_
  · obtain ⟨U, hU, hyU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f y))
    obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ f ⁻¹ᵁ U from hyU)
    exact Opens.mem_iSup.mpr ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, hyV⟩
  · intro p
    obtain ⟨⟨U, V⟩, e⟩ := p
    simp only [ideal_comap_appLE _ _ U V e, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      Ideal.map_mul]

/-- Inverse image commutes with finite products, including the unit ideal. -/
theorem comap_finset_prod {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData)
    (f : Y ⟶ X) : (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top] using
      Scheme.IdealSheafData.comap_top f
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, comap_mul, ih]

end CodexAIGC.Stacks.IdealSheaf

#print axioms CodexAIGC.Stacks.IdealSheaf.ideal_comap_appLE
#print axioms CodexAIGC.Stacks.IdealSheaf.comap_mul
#print axioms CodexAIGC.Stacks.IdealSheaf.comap_finset_prod
