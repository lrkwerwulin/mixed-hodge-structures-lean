import CodexAIGCRelativeConeReplacement
import CodexAIGCRelativeConeExactness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.RelativeHypercohomologyExactness
open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.NativeSheafCoefficients
variable (R : Type) [CommRing R] (X : TopCat)

theorem exact {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ) :
    ∃ h : (hypercohomologyComparisonFunctor X R n).map (RelativeConeReplacement.toSource R X f) ≫
        (hypercohomologyComparisonFunctor X R n).map f = 0,
      (ShortComplex.mk _ _ h).Exact := by
  let H := hypercohomologyComparisonFunctor X R n
  let u := H.map (RelativeConeReplacement.toSource R X f)
  let v := H.map f
  let e₁ := RelativeConeReplacement.iso R X f n
  let e₂ := nativeHypercohomologyComputedIso R X K n
  let e₃ := nativeHypercohomologyComputedIso R X L n
  obtain ⟨h₀,hS⟩ := RelativeConeExactness.exact (nativeGlobalSections R X) (nativeReplacementChainMap R X f) n
  let S := ShortComplex.mk _ _ h₀
  have h₁ : u ≫ e₂.hom = e₁.hom ≫ S.f := RelativeConeReplacement.projection_square R X f n
  have h₂ : v ≫ e₃.hom = e₂.hom ≫ S.g := nativeHypercohomologyComputedIso_naturality R X f n
  have hz : u ≫ v = 0 := by
    apply (cancel_mono e₃.hom).mp
    calc
     _ = u ≫ (v ≫ e₃.hom) := Category.assoc _ _ _
     _ = u ≫ (e₂.hom ≫ S.g) := congrArg (fun m => u ≫ m) h₂
     _ = (u ≫ e₂.hom) ≫ S.g := (Category.assoc _ _ _).symm
     _ = (e₁.hom ≫ S.f) ≫ S.g := congrArg (fun m => m ≫ S.g) h₁
     _ = e₁.hom ≫ (S.f ≫ S.g) := Category.assoc _ _ _
     _ = 0 := by rw [S.zero,comp_zero]
     _ = _ := (zero_comp).symm
  let E : ShortComplex.mk u v hz ≅ S := ShortComplex.isoMk e₁ e₂ e₃ h₁.symm h₂.symm
  exact ⟨hz,(ShortComplex.exact_iff_of_iso E).mpr hS⟩

end CodexAIGC.RelativeHypercohomologyExactness
