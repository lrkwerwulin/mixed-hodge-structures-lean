import CodexAIGCNativeDerivedConeInclusionNaturality
import CodexAIGCNativeSheafComparisonHypercohomologyMate
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-! Exactness in the middle for the native hypercohomology functor on
a short exact sequence of actual bounded-below complexes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.NativeHypercohomologyShortExact

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients

variable (R : Type) [CommRing R] (X : TopCat)

theorem exact {A B C : CochainComplex.Plus (ModuleSheaf R X)}
    (f : A ⟶ B) (g : B ⟶ C) (w : f.hom ≫ g.hom = 0)
    (hs : (ShortComplex.mk f.hom g.hom w).ShortExact) (n : ℤ) :
    ∃ hz : (hypercohomologyComparisonFunctor X R n).map f ≫
        (hypercohomologyComparisonFunctor X R n).map g = 0,
      (ShortComplex.mk _ _ hz).Exact := by
  let F := hypercohomologyComparisonFunctor X R n
  let H := HomotopyCategory.homologyFunctor (ModuleCat R) (.up ℤ) n
  let T := nativeGlobalSectionsReplacementTriangle R X f
  let S := (shortComplexOfDistTriangle T
    (nativeGlobalSectionsReplacementTriangle_distinguished R X f)).map H
  let a := H.mapIso ((nativeComplexDerivedGlobalSectionsFactors R X).app A)
  let b := H.mapIso ((nativeComplexDerivedGlobalSectionsFactors R X).app B)
  let c : F.obj (nativeBoundedMappingCone R X f) ≅ S.X₃ := H.mapIso (nativeDerivedReplacementConeIso R X f)
  let j := nativeBoundedMappingConeInr R X f
  let q : nativeBoundedMappingCone R X f ⟶ C :=
    ⟨CochainComplex.mappingCone.descShortComplex (ShortComplex.mk f.hom g.hom w)⟩
  have hq : QuasiIso q.hom := CochainComplex.mappingCone.quasiIso_descShortComplex hs
  letI : IsIso (F.map q) := hypercohomologyComparisonFunctor_inverts X R n q hq
  have hg : j ≫ q = g := by
    apply ObjectProperty.hom_ext
    exact CochainComplex.mappingCone.inr_descShortComplex (ShortComplex.mk f.hom g.hom w)
  have h₁ : F.map f ≫ b.hom = a.hom ≫ S.f := by
    have hΓ : (nativeBoundedBelowGlobalSectionsFunctor R X).map f = T.mor₁ := by
      let U := (nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)
      change U.map (nativePlusInjectiveHomotopyMap R X f) =
        U.map ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map (nativeReplacementChainMap R X f))
      rw [nativeReplacementChainMap_class]
    have h := (nativeComplexDerivedGlobalSectionsFactors R X).hom.naturality f
    rw [hΓ] at h
    have h' := congrArg H.map h
    simp only [Functor.map_comp] at h'
    exact h'
  have h₂ : F.map j ≫ c.hom = b.hom ≫ S.g := by
    have h := congrArg H.map (nativeDerivedReplacementConeInr_square R X f)
    simp only [Functor.map_comp] at h
    exact h
  let c' := (asIso (F.map q)).symm ≪≫ c
  have h₃ : F.map g ≫ c'.hom = b.hom ≫ S.g := by
    change F.map g ≫ (asIso (F.map q)).inv ≫ c.hom = _
    have hi : F.map q ≫ (asIso (F.map q)).inv ≫ c.hom = c.hom := (asIso (F.map q)).hom_inv_id_assoc c.hom
    rw [← hg, F.map_comp, Category.assoc, hi]
    exact h₂
  have hz : F.map f ≫ F.map g = 0 := by
    apply (cancel_mono c'.hom).mp
    rw [Category.assoc, h₃, ← Category.assoc, h₁, Category.assoc,
      S.zero, comp_zero, zero_comp]
  let e : ShortComplex.mk (F.map f) (F.map g) hz ≅ S :=
    ShortComplex.isoMk a b c' h₁.symm h₃.symm
  exact ⟨hz, (ShortComplex.exact_iff_of_iso e).mpr
    (nativeGlobalSectionsReplacementTriangle_homology_exact R X f n)⟩

end CodexAIGC.NativeHypercohomologyShortExact

#print axioms CodexAIGC.NativeHypercohomologyShortExact.exact
