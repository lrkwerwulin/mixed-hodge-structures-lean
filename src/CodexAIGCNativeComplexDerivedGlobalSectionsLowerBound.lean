import CodexAIGCNativeDerivedGlobalSectionsReplacementIndependence

/-! Actual derived global sections have the same cohomological lower bound
as a bounded-below sheaf complex. Left exactness handles the lowest term
of the genuine CM5a replacement; no vanishing is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeComplexGlobalSectionsRepresentative_isGE
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    (nativeComplexGlobalSectionsRepresentative R X K d).IsGE d := by
  let I := nativeComplexInjectiveReplacement R X K d
  let G := nativeComplexGlobalSectionsRepresentative R X K d
  rw [CochainComplex.isGE_iff]
  intro p hp
  by_cases hpd : p < d - 1
  · exact ExactAt.of_isZero
      ((nativeGlobalSections R X).map_isZero (I.isZero_of_isStrictlyGE (d-1) p hpd))
  · have hpeq : p = d-1 := by omega
    subst p
    have hK : K.ExactAt (d-1) :=
      ExactAt.of_isZero (K.isZero_of_isStrictlyGE d (d-1) (by omega))
    have hI : I.ExactAt (d-1) :=
      (quasiIsoAt_iff_exactAt (nativeComplexInjectiveReplacementι R X K d) (d-1) hK).mp
        inferInstance
    have hIf : (I.sc (d-1)).f = 0 := by
      change I.d ((ComplexShape.up ℤ).prev (d-1)) (d-1) = 0
      exact (I.isZero_of_isStrictlyGE (d-1) _
        (by rw [CochainComplex.prev]; omega)).eq_of_src _ _
    letI : Mono (I.sc (d-1)).g :=
      ((I.sc (d-1)).exact_iff_mono hIf).mp hI
    have hGf : (G.sc (d-1)).f = 0 := by
      change (nativeGlobalSections R X).map (I.sc (d-1)).f = 0
      rw [hIf, CategoryTheory.Functor.map_zero]
    letI : Mono (G.sc (d-1)).g := by
      change Mono ((nativeGlobalSections R X).map (I.sc (d-1)).g)
      infer_instance
    exact ((G.sc (d-1)).exact_iff_mono hGf).mpr inferInstance

lemma nativeHypercohomology_isZero_of_isStrictlyGE
    (K : CochainComplex.Plus (ModuleSheaf R X)) (d n : ℤ)
    [K.obj.IsStrictlyGE d] (hn : n < d) :
    CategoryTheory.Limits.IsZero ((nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj K)) := by
  letI := nativeComplexGlobalSectionsRepresentative_isGE R X K.obj d
  exact CategoryTheory.Limits.IsZero.of_iso
    ((nativeComplexGlobalSectionsRepresentative R X K.obj d).isZero_of_isGE d n hn)
    (nativeHypercohomologyAnyReplacementIso R X K
      (nativeComplexInjectiveReplacement R X K.obj d)
      (nativeComplexInjectiveReplacementι R X K.obj d) n)

lemma nativeHypercohomology_isZero_below_bound
    (K : CochainComplex.Plus (ModuleSheaf R X))
    (n : ℤ) (hn : n < nativePlusLowerBound R X K) :
    CategoryTheory.Limits.IsZero ((nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj K)) := by
  letI := nativeComplexGlobalSectionsRepresentative_isGE R X K.obj
    (nativePlusLowerBound R X K)
  exact CategoryTheory.Limits.IsZero.of_iso
    ((nativeComplexGlobalSectionsRepresentative R X K.obj
      (nativePlusLowerBound R X K)).isZero_of_isGE
        (nativePlusLowerBound R X K) n hn)
    (nativeHypercohomologyComputedIso R X K n)

end CodexAIGC.MixedHodge.NativeModuleSheaves
