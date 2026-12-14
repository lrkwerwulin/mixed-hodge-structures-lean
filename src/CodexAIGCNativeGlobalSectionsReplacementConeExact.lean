import CodexAIGCNativeReplacementMappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor

/-! Prepared, unverified: genuine global sections of the injective
replacement cone yield an exact homology sequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGlobalSectionsReplacementTriangle
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    Triangle (HomotopyCategory (ModuleCat.{u} R) (.up ℤ)) :=
  ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).mapTriangle.obj
    (CochainComplex.mappingCone.triangleh (nativeReplacementChainMap R X f))

lemma nativeGlobalSectionsReplacementTriangle_distinguished
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    nativeGlobalSectionsReplacementTriangle R X f ∈
      distTriang (HomotopyCategory (ModuleCat.{u} R) (.up ℤ)) :=
  ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished (nativeReplacementChainMap R X f))

lemma nativeGlobalSectionsReplacementTriangle_homology_exact
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ) :
    ((shortComplexOfDistTriangle (nativeGlobalSectionsReplacementTriangle R X f)
      (nativeGlobalSectionsReplacementTriangle_distinguished R X f)).map
      (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n)).Exact :=
  (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).map_distinguished_exact _
    (nativeGlobalSectionsReplacementTriangle_distinguished R X f)

lemma nativeGlobalSectionsReplacementTriangle_homology_epi
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ)
    (hz : IsZero ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).obj
      (nativeGlobalSectionsReplacementTriangle R X f).obj₃)) :
    Epi ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).map
      (nativeGlobalSectionsReplacementTriangle R X f).mor₁) := by
  exact (nativeGlobalSectionsReplacementTriangle_homology_exact R X f n).epi_f_iff.mpr
    (hz.eq_of_tgt _ _)

end CodexAIGC.MixedHodge.NativeModuleSheaves
