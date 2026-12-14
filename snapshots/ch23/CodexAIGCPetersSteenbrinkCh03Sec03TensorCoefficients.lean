import CodexAIGCPetersSteenbrinkCh03Sec03SheafTensorCarriers
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import CodexAIGCNativeSheafWeightedMapLift

/-! Change of coefficients for the tensor comparisons in 3.20.
Restriction of scalars is lax monoidal. The tensorator here is specified
on actual local tensors and extended to the actual Koszul total. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000
open scoped TensorProduct CategoryTheory.MonoidalCategory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory CategoryTheory.Limits NativeModuleSheaves NativeSheafCoefficients
open NativeSheafFilteredComplexData Opposite TopologicalSpace

private def sectionTensor (R : Type) [CommRing R] (X : TopCat)
    (A B : ModuleSheaf R X) (U : Opens X) :
    A.obj.obj (op U) ⊗ B.obj.obj (op U) ⟶ (tensorSheaf R X A B).obj.obj (op U) := by
  letI := monoidal R X
  let J := Opens.grothendieckTopology X
  let F := sheafToPresheaf J (ModuleCat R)
  letI : F.LaxMonoidal := (sheafificationAdjunction J (ModuleCat R)).rightAdjointLaxMonoidal
  exact (Functor.LaxMonoidal.μ F A B).app (op U)

variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

/-- The same-ring tensor of the restricted sheaves maps to the
restriction of the target-ring tensor, preserving each local pure tensor. -/
theorem exists_restrictSheafTensor (A B : ModuleSheaf S X) :
    ∃! t : tensorSheaf R X ((restrict X f).obj A) ((restrict X f).obj B) ⟶
        (restrict X f).obj (tensorSheaf S X A B),
      ∀ (U : Opens X) (a : A.obj.obj (op U)) (b : B.obj.obj (op U)),
        (t.hom.app (op U)).hom
            ((sectionTensor R X ((restrict X f).obj A) ((restrict X f).obj B) U).hom (a ⊗ₜ[R] b)) =
          (sectionTensor S X A B U).hom (a ⊗ₜ[S] b) := by
  sorry

def restrictSheafTensor (A B : ModuleSheaf S X) :=
  Classical.choose (exists_restrictSheafTensor X f A B)

/-- The above map on each specified total summand gives restriction of
scalars on both terms of the true tensor complex. -/
theorem exists_restrictComplexTensor (A B : Complex S X) :
    ∃! t : tensorComplex R X ((restrictComplex X f).obj A) ((restrictComplex X f).obj B) ⟶
        (restrictComplex X f).obj (tensorComplex S X A B),
      ∀ (i j n : ℤ) (h : i+j=n),
        tensorComplexInclusion R X ((restrictComplex X f).obj A) ((restrictComplex X f).obj B) i j n h ≫
            t.f n =
          restrictSheafTensor X f (A.X i) (B.X j) ≫
            (restrict X f).map (tensorComplexInclusion S X A B i j n h) := by
  sorry

def restrictComplexTensor (A B : Complex S X) :=
  Classical.choose (exists_restrictComplexTensor X f A B)

def restrictWeightedTensor (A B : BoundedFiltered S X) :
    weightedTensor R X (A.restrictCoefficients f) (B.restrictCoefficients f) ⟶
      (weightedTensor S X A B).restrictCoefficients f :=
  WeightedMap.ofFactors (restrictComplexTensor X f A.complex B.complex) (by intro a; sorry)

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
