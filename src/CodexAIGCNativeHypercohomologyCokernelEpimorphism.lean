import CodexAIGCNativeHypercohomologySourceCone
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-! Prepared: the actual cone of a monomorphism is quasi-isomorphic
to its actual cokernel, and hence computes the same native hypercohomology. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeBoundedCokernel
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨cokernel f.hom, by
    refine ⟨nativePlusLowerBound R X L, ?_⟩
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact IsZero.of_epi ((cokernel.π f.hom).f i)
      (L.obj.isZero_of_isStrictlyGE (nativePlusLowerBound R X L) i hi)⟩

def nativeBoundedConeToCokernel
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    nativeBoundedMappingCone R X f ⟶ nativeBoundedCokernel R X f :=
  ObjectProperty.homMk
    (CochainComplex.mappingCone.descShortComplex (ShortComplex.cokernelSequence f.hom))

instance nativeBoundedConeToCokernel_quasiIso
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) [Mono f.hom] :
    QuasiIso (nativeBoundedConeToCokernel R X f).hom :=
  CochainComplex.mappingCone.quasiIso_descShortComplex
    (show (ShortComplex.cokernelSequence f.hom).ShortExact from
      { exact := ShortComplex.cokernelSequence_exact f.hom
        mono_f := by change Mono f.hom; infer_instance })

def nativeHypercohomologyConeCokernelIso
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) [Mono f.hom] (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj (nativeBoundedMappingCone R X f)) ≅
    (nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj (nativeBoundedCokernel R X f)) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R X)
  let a := nativeBoundedConeToCokernel R X f
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a (show QuasiIso a.hom from inferInstance)
  exact (nativeHypercohomologyFunctor R X n).mapIso (asIso (W.Q.map a))

lemma nativeHypercohomology_map_epi_of_cokernel_zero
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) [Mono f.hom] (n : ℤ)
    (hz : IsZero ((nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj (nativeBoundedCokernel R X f)))) :
    Epi ((nativeHypercohomologyFunctor R X n).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f)) :=
  nativeHypercohomology_map_epi_of_cone_zero R X f n
    (IsZero.of_iso hz (nativeHypercohomologyConeCokernelIso R X f n))

end CodexAIGC.MixedHodge.NativeModuleSheaves
