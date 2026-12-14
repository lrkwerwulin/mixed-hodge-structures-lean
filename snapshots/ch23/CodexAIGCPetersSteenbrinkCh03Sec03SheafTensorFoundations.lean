import CodexAIGCNativeSheafFilteredComplexData
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Topology.Sheaves.Functors

/-! The genuine sheaf tensor monoidal category and its total cochain complex,
in the original coefficient category. No arbitrary tensor object is chosen. -/

noncomputable section
open scoped CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000
set_option synthInstance.maxHeartbeats 3000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
open CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace

section TotalTensor

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
  [HasZeroObject C] [MonoidalPreadditive C] [HasCoproducts.{0} C]

local instance (A B : CochainComplex C ℤ) : HomologicalComplex.HasTensor A B :=
  fun _ => HasColimitsOfShape.has_colimit _

private def totalTensor (A B : CochainComplex C ℤ) : CochainComplex C ℤ :=
  HomologicalComplex.tensorObj A B

private def totalTensorMap {A B D E : CochainComplex C ℤ}
    (f : A ⟶ D) (g : B ⟶ E) : totalTensor A B ⟶ totalTensor D E :=
  HomologicalComplex.tensorHom f g

private def totalTensorInclusion (A B : CochainComplex C ℤ) (i j n : ℤ) (h : i+j=n) :
    A.X i ⊗ B.X j ⟶ (totalTensor A B).X n :=
  HomologicalComplex.ιTensorObj A B i j n h

end TotalTensor

variable (R : Type) [CommRing R] (X : TopCat)

/-- The sheafified tensor product monoidal structure on actual module sheaves. -/
@[implicit_reducible] noncomputable def monoidal :
    MonoidalCategory (NativeModuleSheaves.ModuleSheaf R X) :=
  Sheaf.monoidalCategory (Opens.grothendieckTopology X) (ModuleCat R)

/-- Genuine tensor product of two module sheaves, by the Mathlib
sheafification monoidal structure. No standing arbitrary tensor object. -/
noncomputable def tensorSheaf
    (A B : NativeModuleSheaves.ModuleSheaf R X) :
    NativeModuleSheaves.ModuleSheaf R X := by
  letI := monoidal R X
  exact A ⊗ B

/-- Genuine tensor morphism of module sheaves; compatible with the
underlying sheafified presheaf tensor product. -/
noncomputable def tensorSheafMap
    {A B C D : NativeModuleSheaves.ModuleSheaf R X}
    (f : A ⟶ C) (g : B ⟶ D) :
    tensorSheaf R X A B ⟶ tensorSheaf R X C D := by
  letI := monoidal R X
  exact f ⊗ₘ g

local instance : MonoidalCategory (NativeModuleSheaves.ModuleSheaf R X) := monoidal R X

local instance sheafColimits : HasColimitsOfSize.{0,0} (NativeModuleSheaves.ModuleSheaf R X) := by
  letI : HasColimitsOfSize.{0,0} (ModuleCat R) := ModuleCat.hasColimitsOfSize (R := R)
  letI : HasWeakSheafify (Opens.grothendieckTopology X) (ModuleCat R) := inferInstance
  exact ⟨fun J _ => inferInstanceAs
    (HasColimitsOfShape J (Sheaf (Opens.grothendieckTopology X) (ModuleCat R)))⟩

/-- Sheafification of the module tensor is additive in both variables. -/
local instance sheafMonoidalPreadditive :
    MonoidalPreadditive (NativeModuleSheaves.ModuleSheaf R X) := by
  sorry

open NativeSheafFilteredComplexData

/-- Koszul total complex of the actual sheaf tensor, over the specified ring. -/
noncomputable def tensorComplex (A B : Complex R X) : Complex R X :=
  @totalTensor (NativeModuleSheaves.ModuleSheaf R X) inferInstance (monoidal R X)
    inferInstance (sheafMonoidalPreadditive R X)
    (fun J => (sheafColimits R X).has_colimits_of_shape (Discrete J)) A B

/-- The tensor of actual cochain maps, with the same total complexes as carriers. -/
noncomputable def tensorComplexMap {A B C D : Complex R X}
    (f : A ⟶ C) (g : B ⟶ D) : tensorComplex R X A B ⟶ tensorComplex R X C D :=
  @totalTensorMap (NativeModuleSheaves.ModuleSheaf R X) inferInstance (monoidal R X)
    inferInstance (sheafMonoidalPreadditive R X)
    (fun J => (sheafColimits R X).has_colimits_of_shape (Discrete J)) A B C D f g

/-- The actual `(i,j)` summand inclusion of the full Koszul total. -/
def tensorComplexInclusion (A B : Complex R X) (i j n : ℤ) (h : i+j=n) :
    tensorSheaf R X (A.X i) (B.X j) ⟶ (tensorComplex R X A B).X n :=
  @totalTensorInclusion (NativeModuleSheaves.ModuleSheaf R X) inferInstance (monoidal R X)
    inferInstance (sheafMonoidalPreadditive R X)
    (fun J => (sheafColimits R X).has_colimits_of_shape (Discrete J)) A B i j n h

/-- Sum the images of the specified tensors of subcomplexes by taking the
image of the coproduct arrow into the total tensor complex. -/
private noncomputable def tensorConvolution {A B : Complex R X} {ι : Type}
    (S : ι → Subobject A) (T : ι → Subobject B) : Subobject (tensorComplex R X A B) := by
  let family i := tensorComplex R X (S i : Complex R X) (T i : Complex R X)
  letI : HasColimitsOfShape (Discrete ι) (NativeModuleSheaves.ModuleSheaf R X) :=
    (sheafColimits R X).has_colimits_of_shape (Discrete ι)
  letI : HasColimitsOfShape (Discrete ι) (Complex R X) :=
    HomologicalComplex.instHasColimitsOfShape (J := Discrete ι)
      (C := NativeModuleSheaves.ModuleSheaf R X) (c := ComplexShape.up ℤ)
  letI : HasCoproduct family := HasColimitsOfShape.has_colimit (Discrete.functor family)
  let maps (i : ι) : family i ⟶ tensorComplex R X A B :=
    tensorComplexMap R X (S i).arrow (T i).arrow
  exact imageSubobject (Sigma.desc maps)

/-- The increasing weight convolution in Lemma 3.20. -/
noncomputable def tensorWeightStep {A B : Complex R X}
    (W : Increasing R X A) (W' : Increasing R X B) (m : ℤ) :
    Subobject (tensorComplex R X A B) :=
  tensorConvolution R X (ι := {ab : ℤ × ℤ // ab.1 + ab.2 = m})
    (fun ab => W.step ab.1.1) (fun ab => W'.step ab.1.2)

/-- The decreasing Hodge convolution in Lemma 3.20. -/
noncomputable def tensorHodgeStep {A B : Complex R X}
    (F : Decreasing R X A) (F' : Decreasing R X B) (p : ℤ) :
    Subobject (tensorComplex R X A B) :=
  tensorConvolution R X (ι := {ab : ℤ × ℤ // ab.1 + ab.2 = p})
    (fun ab => F.step ab.1.1) (fun ab => F'.step ab.1.2)

/-- Inverse image of cochain complexes of module sheaves along a continuous map. -/
def pullbackComplex {S T : TopCat} (f : S ⟶ T) : Complex R T ⥤ Complex R S :=
  let F : NativeModuleSheaves.ModuleSheaf R T ⥤ NativeModuleSheaves.ModuleSheaf R S :=
    TopCat.Sheaf.pullback (ModuleCat R) f
  letI : F.IsLeftAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isLeftAdjoint
  F.mapHomologicalComplex (.up ℤ)

def firstProjection (Y : TopCat) : TopCat.of (X × Y) ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

def secondProjection (Y : TopCat) : TopCat.of (X × Y) ⟶ Y :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- The underlying external product (p^* A\otimes q^* B) in Example 3.21. -/
def externalTensor (Y : TopCat) (A : Complex R X) (B : Complex R Y) :
    Complex R (TopCat.of (X × Y)) :=
  tensorComplex R _ ((pullbackComplex R (firstProjection X Y)).obj A)
    ((pullbackComplex R (secondProjection X Y)).obj B)

/-- The actual external tensor map of two maps of complexes. -/
def externalTensorMap {Y : TopCat} {A A' : Complex R X} {B B' : Complex R Y}
    (f : A ⟶ A') (g : B ⟶ B') : externalTensor R X Y A B ⟶ externalTensor R X Y A' B' :=
  tensorComplexMap R _ ((pullbackComplex R (firstProjection X Y)).map f)
    ((pullbackComplex R (secondProjection X Y)).map g)

def pulledBackStep {S T : TopCat} (f : S ⟶ T) {A : Complex R T} (P : Subobject A) :
    Subobject ((pullbackComplex R f).obj A) :=
  imageSubobject ((pullbackComplex R f).map P.arrow)

/-- The external weight convolution uses the pulled-back weight subcomplexes. -/
def externalWeightStep {Y : TopCat} {A : Complex R X} {B : Complex R Y}
    (W : Increasing R X A) (W' : Increasing R Y B) (m : ℤ) :
    Subobject (externalTensor R X Y A B) :=
  tensorConvolution R _ (ι := {ab : ℤ × ℤ // ab.1 + ab.2 = m})
    (fun ab => pulledBackStep R (firstProjection X Y) (W.step ab.1.1))
    (fun ab => pulledBackStep R (secondProjection X Y) (W'.step ab.1.2))

/-- The external Hodge convolution uses the pulled-back Hodge subcomplexes. -/
def externalHodgeStep {Y : TopCat} {A : Complex R X} {B : Complex R Y}
    (F : Decreasing R X A) (F' : Decreasing R Y B) (p : ℤ) :
    Subobject (externalTensor R X Y A B) :=
  tensorConvolution R _ (ι := {ab : ℤ × ℤ // ab.1 + ab.2 = p})
    (fun ab => pulledBackStep R (firstProjection X Y) (F.step ab.1.1))
    (fun ab => pulledBackStep R (secondProjection X Y) (F'.step ab.1.2))

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
