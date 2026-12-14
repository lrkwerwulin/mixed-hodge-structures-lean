import CodexAIGCNativeComplexDerivedGlobalSectionsLowerBound
import Mathlib.Algebra.Homology.Embedding.CochainComplex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.HypercohomologyCohomologicalBound
open MixedHodge.NativeModuleSheaves
variable (R : Type) [Ring R] (X : TopCat)

theorem isZero (C : CochainComplex.Plus (ModuleSheaf R X)) (d n : ℤ)
    [C.obj.IsGE d] (hn : n<d) :
    IsZero ((nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj C)) := by
  let D : CochainComplex.Plus (ModuleSheaf R X) := ⟨C.obj.truncGE d,⟨d,inferInstance⟩⟩
  let f : C ⟶ D := ObjectProperty.homMk (C.obj.πTruncGE d)
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R X)
  have hq : W f := (C.obj.quasiIso_πTruncGE_iff d).mpr inferInstance
  letI : IsIso (W.Q.map f) := Localization.inverts W.Q W f hq
  let F := nativeHypercohomologyFunctor R X n
  let e := asIso (F.map (W.Q.map f))
  have hz := nativeHypercohomology_isZero_of_isStrictlyGE R X D d n hn
  exact hz.of_iso e

end CodexAIGC.HypercohomologyCohomologicalBound
