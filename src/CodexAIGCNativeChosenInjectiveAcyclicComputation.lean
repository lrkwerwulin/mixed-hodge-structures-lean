import CodexAIGCNativeAcyclicReplacementComputationSquare
import CodexAIGCNativeHypercohomologyAnyReplacementNaturality

/-! Actual: the chosen injective augmentation followed by B.18 is
exactly the original chosen injective computation, at the actual arrow. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeChosenInjectivePlus (C : CochainComplex.Plus (ModuleSheaf R X)) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨nativePlusInjectiveComplex R X C, ⟨nativePlusLowerBound R X C - 1, inferInstance⟩⟩

def nativeChosenInjectivePlusArrow (C : CochainComplex.Plus (ModuleSheaf R X)) :
    C ⟶ nativeChosenInjectivePlus R X C :=
  ObjectProperty.homMk (nativeComplexInjectiveReplacementι R X C.obj (nativePlusLowerBound R X C))

lemma nativeChosenInjectivePlusTerm_acyclic
    (C : CochainComplex.Plus (ModuleSheaf R X)) (i : ℤ) :
    NativeGlobalSectionsAcyclic R X ((nativeChosenInjectivePlus R X C).obj.X i) := by
  intro n
  change IsZero ((nativeDerivedGlobalSections R X (n + 1)).obj
    ((nativePlusInjectiveComplex R X C).X i))
  exact nativeHigherGlobalSections_injective R X _ n

lemma nativeChosenInjectivePlusArrow_computed_square
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).map
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map
          (nativeChosenInjectivePlusArrow R X C)) ≫
      (nativeAcyclicHypercohomologyComputedIso R X (nativeChosenInjectivePlus R X C)
        (nativeChosenInjectivePlusTerm_acyclic R X C) n).hom =
      (nativeHypercohomologyComputedIso R X C n).hom := by
  let I := nativePlusInjectiveComplex R X C
  let a := nativeComplexInjectiveReplacementι R X C.obj (nativePlusLowerBound R X C)
  have hc : nativeHypercohomologyAnyReplacementIso R X C I a n =
      nativeHypercohomologyComputedIso R X C n := by
    dsimp only [I, a]
    simp only [nativeHypercohomologyAnyReplacementIso,
      nativeHypercohomologyComputedIso, nativeAnyReplacementIso_self]
    rfl
  letI : QuasiIso (𝟙 I : I ⟶ I) := inferInstance
  let G := (nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)
  have hid : homologyMap (G.map (𝟙 I : I ⟶ I)) n = 𝟙 ((G.obj I).homology n) := by
    rw [CategoryTheory.Functor.map_id, homologyMap_id]
  have hi := nativeAcyclicHypercohomologyComputedIso_anyReplacement R X
    (nativeChosenInjectivePlus R X C) (nativeChosenInjectivePlusTerm_acyclic R X C)
    I (𝟙 I) n
  have hi' : (nativeAcyclicHypercohomologyComputedIso R X (nativeChosenInjectivePlus R X C)
      (nativeChosenInjectivePlusTerm_acyclic R X C) n).hom =
      (nativeHypercohomologyAnyReplacementIso R X (nativeChosenInjectivePlus R X C) I (𝟙 I) n).hom := by
    calc
      _ = (nativeAcyclicHypercohomologyComputedIso R X (nativeChosenInjectivePlus R X C)
        (nativeChosenInjectivePlusTerm_acyclic R X C) n).hom ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = _ := (congrArg (fun t =>
        (nativeAcyclicHypercohomologyComputedIso R X (nativeChosenInjectivePlus R X C)
          (nativeChosenInjectivePlusTerm_acyclic R X C) n).hom ≫ t) hid.symm).trans hi
  have h := nativeHypercohomologyAnyReplacementIso_naturality R X
    (nativeChosenInjectivePlusArrow R X C) I I a (𝟙 I) (𝟙 I)
    (by change a ≫ 𝟙 _ = a ≫ 𝟙 _; rfl) n
  have h₁ := congrArg (fun t =>
    (nativeHypercohomologyFunctor R X n).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map
        (nativeChosenInjectivePlusArrow R X C)) ≫ t) hi'
  have h₂ := congrArg (fun t => t.hom ≫ homologyMap (G.map (𝟙 I)) n) hc
  have h₃ := congrArg (fun t => (nativeHypercohomologyComputedIso R X C n).hom ≫ t) hid
  exact ((h₁.trans h).trans h₂).trans (h₃.trans (Category.comp_id _))
end CodexAIGC.MixedHodge.NativeModuleSheaves






