import CodexAIGCNativeAcyclicFiniteSums
import CodexAIGCNativeCycleGlobalSectionsAcyclic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Prepared, unverified: a genuine coproduct with finite nonzero support
is a finite biproduct, and therefore preserves actual Γ-acyclicity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AcyclicResolution
open CategoryTheory CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v w
variable {C : Type u} [Category C] [Preadditive C]

def finiteSupportCoproductIso {ι : Type v} (A : ι → C) (s : Finset ι)
    [HasCoproduct A] [HasBiproduct (fun i : {i // i ∈ s} => A i.1)]
    (hz : ∀ i, i ∉ s → IsZero (A i)) :
    (∐ A) ≅ ⨁ (fun i : {i // i ∈ s} => A i.1) := by
  classical
  refine
    { hom := Sigma.desc (fun i => if hi : i ∈ s then
        biproduct.ι (fun j : {j // j ∈ s} => A j.1) ⟨i, hi⟩ else 0)
      inv := biproduct.desc (fun i : {i // i ∈ s} => Sigma.ι A i.1)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply Sigma.hom_ext
    intro i
    by_cases hi : i ∈ s
    · simp [hi]
    · exact (hz i hi).eq_of_src _ _
  · apply biproduct.hom_ext'
    intro i
    simp [i.2]

variable {D : Type w} [Category D] [Preadditive D]

/-- An additive functor commutes with a coproduct with finite nonzero support. -/
def mapFiniteSupportCoproductIso [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] {ι : Type} (A : ι → C) (s : Finset ι)
    [HasCoproduct A] [HasCoproduct (F.obj ∘ A)] (hz : ∀ i, i ∉ s → IsZero (A i)) :
    (∐ (F.obj ∘ A)) ≅ F.obj (∐ A) :=
  finiteSupportCoproductIso (F.obj ∘ A) s (fun i hi => F.map_isZero (hz i hi)) ≪≫
    (F.mapBiproduct (fun i : {i // i ∈ s} => A i.1)).symm ≪≫
    (F.mapIso (finiteSupportCoproductIso A s hz)).symm

@[reassoc]
theorem mapFiniteSupportCoproductIso_inclusion
    [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] {ι : Type} (A : ι → C) (s : Finset ι)
    [HasCoproduct A] [HasCoproduct (F.obj ∘ A)] (hz : ∀ i, i ∉ s → IsZero (A i))
    (i : ι) :
    Sigma.ι (F.obj ∘ A) i ≫ (mapFiniteSupportCoproductIso F A s hz).hom =
      F.map (Sigma.ι A i) := by
  classical
  by_cases hi : i ∈ s
  · have hι :
        Sigma.ι (F.obj ∘ A) i ≫
          (finiteSupportCoproductIso (F.obj ∘ A) s
            (fun j hj => F.map_isZero (hz j hj))).hom =
        biproduct.ι (fun j : {j // j ∈ s} => F.obj (A j.1)) ⟨i, hi⟩ := by
      simp [finiteSupportCoproductIso, hi]
    simp only [mapFiniteSupportCoproductIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
    rw [← Category.assoc, hι, ← Category.assoc, Functor.mapBiproduct_inv, biproduct.ι_desc,
      ← F.map_comp]
    congr 1
    simp [finiteSupportCoproductIso]
  · exact (F.map_isZero (hz i hi)).eq_of_src _ _

end CodexAIGC.MixedHodge.AcyclicResolution
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGlobalSectionsAcyclic_finiteSupportCoproduct
    {ι : Type} (A : ι → ModuleSheaf R X) (s : Finset ι) [HasCoproduct A]
    (hz : ∀ i, i ∉ s → IsZero (A i))
    (hA : ∀ i, i ∈ s → NativeGlobalSectionsAcyclic R X (A i)) :
    NativeGlobalSectionsAcyclic R X (∐ A) := by
  apply nativeGlobalSectionsAcyclic_of_iso R X
    (AcyclicResolution.finiteSupportCoproductIso A s hz).symm
  exact nativeGlobalSectionsAcyclic_finiteBiproduct R X
    (fun i : {i // i ∈ s} => A i.1) (fun i => hA i.1 i.2)

end CodexAIGC.MixedHodge.NativeModuleSheaves
