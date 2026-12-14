import CodexAIGCModuleSheafFlasqueShortExact
import CodexAIGCNativeGlobalSectionsScalarComparison

/-! Actual global sections preserve a short exact sequence whose kernel
sheaf is actually flasque. Surjectivity is obtained from the proved
flasque lifting theorem and the canonical whole-section evaluation iso. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
variable {M : Type} [TopologicalSpace M]
local instance : (nativeGlobalSections ℝ (TopCat.of M)).IsRightAdjoint := by
  dsimp only [nativeGlobalSections]
  infer_instance
local instance : (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  infer_instance

lemma nativeFlasqueGlobalSections_map_epi
    (S : ShortComplex (ModuleSheaf ℝ (TopCat.of M))) (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] : Epi ((nativeGlobalSections ℝ (TopCat.of M)).map S.g) := by
  let e := NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) ℝ
  letI : Epi ((NativeSheafCoefficients.wholeSections (TopCat.of M) ℝ).map S.g) := by
    change Epi (S.g.hom.app (op (⊤ : Opens M)))
    exact ModuleSheafFlasque.epi_of_shortExact hS
  have hn := e.hom.naturality S.g
  change (nativeGlobalSections ℝ (TopCat.of M)).map S.g ≫ (e.app S.X₃).hom =
    (e.app S.X₂).hom ≫
      (NativeSheafCoefficients.wholeSections (TopCat.of M) ℝ).map S.g at hn
  have he : (nativeGlobalSections ℝ (TopCat.of M)).map S.g =
      (e.app S.X₂).hom ≫
        (NativeSheafCoefficients.wholeSections (TopCat.of M) ℝ).map S.g ≫
        (e.app S.X₃).inv := by
    rw [←Category.assoc,←hn,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [he]
  infer_instance

lemma nativeFlasqueGlobalSections_shortExact
    (S : ShortComplex (ModuleSheaf ℝ (TopCat.of M))) (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] :
    (S.map (nativeGlobalSections ℝ (TopCat.of M))).ShortExact := by
  letI : Mono S.f := hS.mono_f
  letI : Epi ((nativeGlobalSections ℝ (TopCat.of M)).map S.g) :=
    nativeFlasqueGlobalSections_map_epi S hS
  exact ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel (nativeGlobalSections ℝ (TopCat.of M))
      inferInstance inferInstance)
    (by change Mono ((nativeGlobalSections ℝ (TopCat.of M)).map S.f); infer_instance)
    (by change Epi ((nativeGlobalSections ℝ (TopCat.of M)).map S.g); infer_instance)

end CodexAIGC.MixedHodge.NativeModuleSheaves
