import CodexAIGCNativeGodementSectionsGradedComparison
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

/-! Prepared, unverified: bounded source arrows have genuine mapped image
factorisations, by the local kernel/image SES rather than global Γ exactness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGodementSections_factorThruImage_epi
    {K L : CochainComplex (ModuleSheaf R X) ℤ} (f : K ⟶ L)
    (d : ℤ) [K.IsStrictlyGE d] :
    Epi ((nativeGodementSectionsComplexFunctor R X).map (factorThruImage f)) := by
  let S := ShortComplex.kernelSequence (factorThruImage f)
  letI : Epi S.g := by
    change Epi (factorThruImage f)
    infer_instance
  have hS : S.ShortExact := { exact := ShortComplex.kernelSequence_exact _ }
  letI : CochainComplex.IsStrictlyGE S.X₁ d := by
    change CochainComplex.IsStrictlyGE (kernel (factorThruImage f)) d
    exact nativeKernelComplex_isStrictlyGE R X (factorThruImage f) d
  exact (nativeGodementSections_shortExact R X S hS d).epi_g

def nativeGodementSectionsImageFactorisation
    {K L : CochainComplex (ModuleSheaf R X) ℤ} (f : K ⟶ L)
    (d : ℤ) [K.IsStrictlyGE d] :
    StrongEpiMonoFactorisation ((nativeGodementSectionsComplexFunctor R X).map f) := by
  let F := nativeGodementSectionsComplexFunctor R X
  letI := nativeGodementSections_factorThruImage_epi R X f d
  exact { I := F.obj (image f)
          m := F.map (image.ι f)
          e := F.map (factorThruImage f)
          e_strong_epi := strongEpi_of_epi _
          fac := by rw [← F.map_comp, image.fac] }

def nativeGodementSectionsImageIso
    {K L : CochainComplex (ModuleSheaf R X) ℤ} (f : K ⟶ L)
    (d : ℤ) [K.IsStrictlyGE d] :
    image ((nativeGodementSectionsComplexFunctor R X).map f) ≅
      (nativeGodementSectionsComplexFunctor R X).obj (image f) :=
  IsImage.isoExt (Image.isImage _)
    (nativeGodementSectionsImageFactorisation R X f d).toMonoIsImage

@[reassoc]
lemma nativeGodementSectionsImageIso_hom_ι
    {K L : CochainComplex (ModuleSheaf R X) ℤ} (f : K ⟶ L)
    (d : ℤ) [K.IsStrictlyGE d] :
    (nativeGodementSectionsImageIso R X f d).hom ≫
      (nativeGodementSectionsComplexFunctor R X).map (image.ι f) =
    image.ι ((nativeGodementSectionsComplexFunctor R X).map f) :=
  IsImage.isoExt_hom_m _ _

@[reassoc]
lemma nativeGodementSectionsImageIso_factor
    {K L : CochainComplex (ModuleSheaf R X) ℤ} (f : K ⟶ L)
    (d : ℤ) [K.IsStrictlyGE d] :
    factorThruImage ((nativeGodementSectionsComplexFunctor R X).map f) ≫
      (nativeGodementSectionsImageIso R X f d).hom =
    (nativeGodementSectionsComplexFunctor R X).map (factorThruImage f) :=
  IsImage.e_isoExt_hom _ _

end CodexAIGC.MixedHodge.NativeModuleSheaves