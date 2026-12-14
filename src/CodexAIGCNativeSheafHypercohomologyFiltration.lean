import Mathlib.Data.Complex.Basic
import CodexAIGCNativeSheafBoundedSubquotients
import CodexAIGCNativeComplexDerivedGlobalSectionsComputation

/-! Prepared and unverified: the Hodge filtration on genuine native
hypercohomology is the image of hypercohomology of the actual filtered
subcomplex. No filtered RΓ representative or global filtration bound is
assumed or asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits
variable {X : TopCat}

 def boundedHodgeStep (C : CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X))
    (F : Decreasing ℂ X C.obj) (p : ℤ) :
    CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X) :=
  ⟨F.step p, by
    obtain ⟨n, hn⟩ := C.property
    letI := hn
    exact ⟨n, subcomplex_isStrictlyGE (F.step p) n⟩⟩

 def hodgeInclusion (C : CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X))
    (F : Decreasing ℂ X C.obj) (p : ℤ) : boundedHodgeStep C F p ⟶ C :=
  ObjectProperty.homMk (F.step p).arrow

 def hypercohomologyHodgeStep
    (C : CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X))
    (F : Decreasing ℂ X C.obj) (n p : ℤ) :
    Submodule ℂ ((NativeModuleSheaves.nativeHypercohomologyFunctor ℂ X n).obj
      ((CochainComplex.Plus.quasiIso (NativeModuleSheaves.ModuleSheaf ℂ X)).Q.obj C)) :=
  LinearMap.range ((NativeModuleSheaves.nativeHypercohomologyFunctor ℂ X n).map
    ((CochainComplex.Plus.quasiIso (NativeModuleSheaves.ModuleSheaf ℂ X)).Q.map
      (hodgeInclusion C F p))).hom

def hodgeTransition
    (C : CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X))
    (F : Decreasing ℂ X C.obj) {p q : ℤ} (hpq : p ≤ q) :
    boundedHodgeStep C F q ⟶ boundedHodgeStep C F p :=
  ObjectProperty.homMk (Subobject.ofLE (F.step q) (F.step p) (F.antitone hpq))

theorem hodgeTransition_comp
    (C : CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X))
    (F : Decreasing ℂ X C.obj) {p q : ℤ} (hpq : p ≤ q) :
    hodgeTransition C F hpq ≫ hodgeInclusion C F p = hodgeInclusion C F q := by
  apply ObjectProperty.hom_ext
  exact Subobject.ofLE_arrow (F.antitone hpq)

theorem hypercohomologyHodgeStep_antitone
    (C : CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X))
    (F : Decreasing ℂ X C.obj) (n : ℤ) :
    Antitone (fun p => hypercohomologyHodgeStep C F n p) := by
  intro p q hpq y hy
  rcases hy with ⟨x, rfl⟩
  let D := (CochainComplex.Plus.quasiIso (NativeModuleSheaves.ModuleSheaf ℂ X)).Q ⋙
    NativeModuleSheaves.nativeHypercohomologyFunctor ℂ X n
  refine ⟨(D.map (hodgeTransition C F hpq)).hom x, ?_⟩
  change ((D.map (hodgeTransition C F hpq) ≫ D.map (hodgeInclusion C F p)).hom x) =
    (D.map (hodgeInclusion C F q)).hom x
  rw [← CategoryTheory.Functor.map_comp, hodgeTransition_comp]
end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData