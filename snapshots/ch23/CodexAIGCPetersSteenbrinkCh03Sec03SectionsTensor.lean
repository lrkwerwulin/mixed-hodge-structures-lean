import CodexAIGCPetersSteenbrinkCh03Sec03SheafTensorFoundations
import CodexAIGCNativeSheafMonoidalGlobalSections

/-! The genuine cochain-level sections product underlying (B–13). -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory NativeModuleSheaves NativeSheafFilteredComplexData

variable (R : Type) [CommRing R] (X : TopCat)

def cochainSections : Complex R X ⥤ CochainComplex (ModuleCat R) ℤ :=
  (nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)

/-- On each summand of the Koszul total, the ordinary product applies
the actual sections tensorator and then the corresponding inclusion. -/
theorem exists_cochainSectionsTensor (A B : Complex R X) :
    ∃! μ : HomologicalComplex.tensorObj ((cochainSections R X).obj A) ((cochainSections R X).obj B) ⟶
        (cochainSections R X).obj (tensorComplex R X A B),
      ∀ (i j n : ℤ) (h : i+j=n),
        HomologicalComplex.ιTensorObj ((cochainSections R X).obj A) ((cochainSections R X).obj B) i j n h ≫
          μ.f n = NativeMonoidalSections.nativeGlobalSectionsTensorator R X (A.X i) (B.X j) ≫
          (nativeGlobalSections R X).map (tensorComplexInclusion R X A B i j n h) := by
  sorry

def cochainSectionsTensor (A B : Complex R X) :=
  Classical.choose (exists_cochainSectionsTensor R X A B)

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
