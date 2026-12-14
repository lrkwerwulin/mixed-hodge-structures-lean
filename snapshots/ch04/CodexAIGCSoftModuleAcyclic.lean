import CodexAIGCSoftModuleExactness
import CodexAIGCNativeObjectAcyclicDimensionShift
import CodexAIGCNativeGlobalSectionsScalarComparison

/-! Dimension shifting for soft module sheaves on compact Hausdorff spaces.
The topological lifting and quotient steps are adapted from the pinned Stacks
port of 09V4. We use the existing Lean right-derived functor long exact sequence. -/

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CodexAIGC.MixedHodge.NativeModuleSheaves

namespace CodexAIGC.ProperBaseChange

variable {Z : TopCat.{0}} {R : Type} [CommRing R]

private def injectiveCokernelSequence (A : ModuleSheaf R Z) :
    ShortComplex (ModuleSheaf R Z) :=
  ShortComplex.mk (Injective.ι A) (cokernel.π (Injective.ι A))
    (cokernel.condition (Injective.ι A))

private theorem injectiveCokernelSequence_shortExact (A : ModuleSheaf R Z) :
    (injectiveCokernelSequence A).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := by change Mono (Injective.ι A); infer_instance
  epi_g := by change Epi (cokernel.π (Injective.ι A)); infer_instance

variable [CompactSpace Z] [T2Space Z]

/-- Global sections take a short exact sequence with soft kernel to a
surjection on the last two terms on compact Hausdorff spaces. -/
theorem nativeGlobalSections_map_epi_of_isSoft (S : ShortComplex (ModuleSheaf R Z))
    (hS : S.ShortExact) (hsoft : IsSoft S.X₁) :
    Epi ((nativeGlobalSections R Z).map S.g) := by
  let e := CodexAIGC.MixedHodge.NativeSheafCoefficients.globalSectionsWholeIso Z R
  have hs : Epi (S.g.hom.app (op (⊤ : Opens Z))) :=
    (ModuleCat.epi_iff_surjective (S.g.hom.app (op ⊤))).mpr
      (surjective_sections_of_isSoft hS hsoft)
  let F := CodexAIGC.MixedHodge.NativeSheafCoefficients.wholeSections Z R
  letI : Epi (F.map S.g) := hs
  haveI : Epi (F.map S.g ≫ (e.app S.X₃).inv) := inferInstance
  exact epi_of_epi_fac (e.inv.naturality S.g).symm

/-- Soft module sheaves on compact Hausdorff spaces have vanishing
positive right-derived global sections. -/
theorem nativeGlobalSectionsAcyclic_of_isSoft (A : ModuleSheaf R Z) (hA : IsSoft A) :
    NativeGlobalSectionsAcyclic R Z A := by
  intro n
  induction n generalizing A with
  | zero =>
      let S := injectiveCokernelSequence A
      have hs : S.ShortExact := injectiveCokernelSequence_shortExact A
      let e := nativeDerivedGlobalSectionsZeroIso R Z
      have hΓ : Epi ((nativeGlobalSections R Z).map S.g) :=
        nativeGlobalSections_map_epi_of_isSoft S hs hA
      letI := hΓ
      haveI : Epi ((nativeGlobalSections R Z).map S.g ≫ (e.app S.X₃).inv) :=
        inferInstance
      letI : Epi ((nativeDerivedGlobalSections R Z 0).map S.g) :=
        epi_of_epi_fac (e.inv.naturality S.g).symm
      have hδ : nativeObjectDerivedGlobalSectionsConnecting R Z S hs 0 = 0 :=
        (nativeObjectDerivedGlobalSections_exact_after_g R Z S hs 0).epi_f_iff.mp inferInstance
      letI : Injective S.X₂ := by
        dsimp [S, injectiveCokernelSequence]
        infer_instance
      exact (nativeObjectDerivedGlobalSections_exact_after_connecting R Z S hs 0).isZero_X₂_iff.mpr
        ⟨hδ, (nativeHigherGlobalSections_injective R Z S.X₂ 0).eq_of_tgt _ _⟩
  | succ n ih =>
      let S := injectiveCokernelSequence A
      have hs : S.ShortExact := injectiveCokernelSequence_shortExact A
      letI : Injective S.X₂ := by
        dsimp [S, injectiveCokernelSequence]
        infer_instance
      letI : TopCat.Sheaf.IsFlasque S.X₂ := isFlasque_of_injective S.X₂
      have hQ : IsSoft S.X₃ := IsSoft.of_shortExact hs hA (IsSoft.of_isFlasque S.X₂)
      exact (nativeObjectDerivedGlobalSections_exact_after_connecting R Z S hs (n+1)).isZero_X₂_iff.mpr
        ⟨(ih S.X₃ hQ).eq_of_src _ _,
          (nativeHigherGlobalSections_injective R Z S.X₂ (n+1)).eq_of_tgt _ _⟩

#print axioms nativeGlobalSections_map_epi_of_isSoft
#print axioms nativeGlobalSectionsAcyclic_of_isSoft

end CodexAIGC.ProperBaseChange
