import CodexAIGCNativeFlatDerivedRestrictionCohomology
import CodexAIGCNativeSheafComparisonHypercohomologyMate

/-! Actual: the canonical flat hypercohomology restriction
comparison is natural on actual bounded-below sheaf chain maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
local instance : (ModuleCat.restrictScalars f).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars f)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars f) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars f) from
      ⟨inferInstance, inferInstance⟩)

lemma flatRestrictHypercohomologyIso_naturality (hf : f.Flat)
    {C D : CochainComplex.Plus (ModuleSheaf S X)} (g : C ⟶ D) (n : ℤ) :
    (hypercohomologyComparisonFunctor X R n).map (restrictPlusMap X f g) ≫
      (flatRestrictHypercohomologyIso X f hf D n).hom =
    (flatRestrictHypercohomologyIso X f hf C n).hom ≫
      (ModuleCat.restrictScalars f).map
        ((hypercohomologyComparisonFunctor X S n).map g) := by
  let HR := HomotopyCategory.homologyFunctor (ModuleCat R) (.up ℤ) n
  let J := nativeComplexDerivedGlobalSections S X
  let Q := (CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q
  let U := ModuleCat.restrictScalars f
  let μ := homotopyMappedCohomologyNatIso U (.up ℤ) n
  let eC := flatRestrictComplexDerivedGlobalSectionsIso X f hf C
  let eD := flatRestrictComplexDerivedGlobalSectionsIso X f hf D
  have hc := congrArg Iso.hom
    (flatRestrictComplexDerivedGlobalSectionsIso_cohomology X f hf C n)
  have hd := congrArg Iso.hom
    (flatRestrictComplexDerivedGlobalSectionsIso_cohomology X f hf D n)
  have hs := congrArg HR.map
    (flatRestrictComplexDerivedGlobalSectionsIso_naturality X f hf g)
  simp only [Functor.map_comp] at hs
  have hm := μ.hom.naturality (J.map (Q.map g))
  change HR.map eC.hom ≫ μ.hom.app (J.obj (Q.obj C)) =
    (flatRestrictHypercohomologyIso X f hf C n).hom at hc
  change HR.map eD.hom ≫ μ.hom.app (J.obj (Q.obj D)) =
    (flatRestrictHypercohomologyIso X f hf D n).hom at hd
  rw [← hc, ← hd]
  calc
    _ = (HR.map eC.hom ≫
        HR.map ((U.mapHomotopyCategory (.up ℤ)).map (J.map (Q.map g)))) ≫
        μ.hom.app (J.obj (Q.obj D)) := by
      rw [← Category.assoc]
      exact congrArg (fun t => t ≫ μ.hom.app (J.obj (Q.obj D))) hs
    _ = _ := by
      have hh := congrArg (fun t => HR.map eC.hom ≫ t) hm
      simp only [Functor.comp_map] at hh
      convert hh using 1 <;> rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients



