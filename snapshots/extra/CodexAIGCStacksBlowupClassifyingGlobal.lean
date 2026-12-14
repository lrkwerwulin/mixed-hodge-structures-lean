import CodexAIGCStacksBlowupClassifyingGluing
import CodexAIGCStacksIdealSheafComap
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The classifying morphism to the relative Rees blowup

Glue the affine construction for Stacks tag 0806 on the actual Rees blowup.
The local regular-generator condition is expressed on the inverse image of
the original ideal sheaf.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace CodexAIGC.Stacks.IdealSheaf

universe u

namespace CodexAIGC.Stacks.Blowup

/-- Flat ring maps preserve nonzerodivisors. -/
theorem map_nonZeroDivisor_of_flat {R B : Type*} [CommRing R] [CommRing B]
    (φ : R →+* B) (hφ : φ.Flat) {t : R} (ht : t ∈ nonZeroDivisors R) :
    φ t ∈ nonZeroDivisors B := by
  letI : Algebra R B := φ.toAlgebra
  letI : Module.Flat R B := hφ
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) ht
  have hleft : IsLeftRegular (φ t) := by
    intro a b hab
    apply h
    change t • a = t • b
    simpa only [Algebra.smul_def, φ.algebraMap_toAlgebra] using hab
  refine isRegular_iff_mem_nonZeroDivisors.mp ⟨hleft, ?_⟩
  intro a b hab
  apply hleft
  change φ t * a = φ t * b
  change a * φ t = b * φ t at hab
  rwa [mul_comm (φ t) a, mul_comm (φ t) b]

variable {S T : Scheme.{u}}

private theorem exists_lift_affineOpen (I : S.IdealSheafData) (f : T ⟶ S)
    (U : S.affineOpens) (W : T.affineOpens) (hWU : W.1 ≤ f ⁻¹ᵁ U.1)
    (t : Γ(T, W.1)) (ht : t ∈ nonZeroDivisors Γ(T, W.1))
    (hgen : (I.comap f).ideal W = Ideal.span {t}) :
    ∃ g : W.1.toScheme ⟶ blowUp I, g ≫ blowUpToBase I = W.1.ι ≫ f := by
  let g : W.1.toScheme ⟶ U.1.toScheme := f.resLE U.1 W.1 hWU
  let h := g ≫ U.2.isoSpec.hom
  let e := W.1.topIso.inv
  letI : IsAffine U.1.toScheme := U.2
  letI : IsAffine W.1.toScheme := W.2
  have hring : specHomRingHom h = (U.1.topIso.inv ≫ g.appTop).hom := by
    unfold specHomRingHom h
    rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hloc : (I.comap f).comap W.1.ι = (I.comap U.1.ι).comap g := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    rw [show g ≫ U.1.ι = W.1.ι ≫ f from Scheme.Hom.resLE_comp_ι f hWU]
  have hmap : (I.ideal U).map (specHomRingHom h) = Ideal.span {e.hom t} := by
    rw [hring, CommRingCat.hom_comp, ← Ideal.map_map,
      ← ideal_comap_ι_top I U.2 (isAffineOpen_top U.1.toScheme),
      ← ideal_comap_top_of_isAffine (I.comap U.1.ι) g,
      ← hloc, ideal_comap_ι_top (I.comap f) W.2 (isAffineOpen_top W.1.toScheme),
      hgen, Ideal.map_span, Set.image_singleton]
  have he : e.hom.Flat := RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso W.1.topIso.inv)
  obtain ⟨l, hl⟩ := exists_hom_toSpec (I.ideal U) h (e.hom t) hmap
    (map_nonZeroDivisor_of_flat e.hom he ht)
  refine ⟨l ≫ blowUpChart I U, ?_⟩
  calc
    (l ≫ blowUpChart I U) ≫ blowUpToBase I =
        l ≫ (toSpec (I.ideal U) ≫ U.2.isoSpec.inv) ≫ U.1.ι := by
      rw [Category.assoc, ← (isPullback_blowUpChart I U).w, chartToOpen_eq]
    _ = (l ≫ toSpec (I.ideal U)) ≫ U.2.isoSpec.inv ≫ U.1.ι := by
      simp only [Category.assoc]
    _ = W.1.ι ≫ f := by
      rw [hl]
      simp only [h, Category.assoc, Iso.hom_inv_id_assoc, g, Scheme.Hom.resLE_comp_ι]

/-- The relative Rees blowup represents lifts on schemes where the inverse
image of its centre has a nonzerodivisor generator on affine neighborhoods. -/
theorem existsUnique_hom_blowUp_of_locallyRegular (I : S.IdealSheafData) (f : T ⟶ S)
    (hreg : ∀ x : T, ∃ W : T.affineOpens, x ∈ W.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(T, W.1), (I.comap f).ideal W = Ideal.span {t}) :
    ∃! g : T ⟶ blowUp I, g ≫ blowUpToBase I = f := by
  classical
  have localLift (x : T) : ∃ W : T.Opens, x ∈ W ∧
      ∃ g : W.toScheme ⟶ blowUp I, g ≫ blowUpToBase I = W.ι ≫ f := by
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f x))
    obtain ⟨W₀, hxW₀, t, ht, hgen⟩ := hreg x
    obtain ⟨W, hW, hxW, hsub⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ W₀.1 ⊓ (f ⁻¹ᵁ U) from ⟨hxW₀, hxU⟩)
    have hsub' : W ≤ W₀.1 ⊓ f ⁻¹ᵁ U := hsub
    have hWW₀ : W ≤ W₀.1 := hsub'.trans inf_le_left
    let φ := (T.presheaf.map (homOfLE hWW₀).op).hom
    have hφ := Scheme.flat_presheaf_map_of_isAffineOpen hW W₀.2 hWW₀
    have hgen' : (I.comap f).ideal ⟨W, hW⟩ = Ideal.span {φ t} := by
      rw [← (I.comap f).map_ideal (U := ⟨W, hW⟩) (V := W₀) hWW₀,
        hgen, Ideal.map_span, Set.image_singleton]
      rfl
    exact ⟨W, hxW, exists_lift_affineOpen I f ⟨U, hU⟩ ⟨W, hW⟩
      (hsub'.trans inf_le_right) (φ t) (map_nonZeroDivisor_of_flat φ hφ ht) hgen'⟩
  choose W hxW lifts using localLift
  have hW : IsOpenCover W := IsOpenCover.mk
    (top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨x, hxW x⟩)
  exact existsUnique_hom_blowUp_of_isOpenCover I f hreg W hW lifts

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.existsUnique_hom_blowUp_of_locallyRegular
#print axioms CodexAIGC.Stacks.Blowup.map_nonZeroDivisor_of_flat
