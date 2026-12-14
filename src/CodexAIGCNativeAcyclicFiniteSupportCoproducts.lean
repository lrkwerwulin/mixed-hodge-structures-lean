import CodexAIGCNativeAcyclicFiniteSums
import CodexAIGCNativeCycleGlobalSectionsAcyclic

/-! Prepared, unverified: a genuine coproduct with finite nonzero support
is a finite biproduct, and therefore preserves actual Γ-acyclicity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AcyclicResolution
open CategoryTheory CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v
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
