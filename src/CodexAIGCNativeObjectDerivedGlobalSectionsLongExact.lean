import CodexAIGCNativeObjectDerivedAdditivity
import CodexAIGCNativeObjectDerivedTriangleSecondMap

/-! Prepared, unverified: object derived global sections inherit the genuine
long exact sequence of the actual replacement triangle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeObjectDerivedConnecting_square
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (nativeObjectDerivedTriangleThirdIso R X S hS n).hom ≫
      nativeObjectDerivedGlobalSectionsConnecting R X S hS n =
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequenceδ
      (nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S))
      (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega) ≫
      (nativeObjectDerivedTriangleFirstIso R X S (n+1)).hom := by
  simp only [nativeObjectDerivedGlobalSectionsConnecting,
    Iso.hom_inv_id_assoc]

lemma nativeObjectDerivedGlobalSections_exact_middle
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (S.map (nativeDerivedGlobalSections R X n)).Exact := by
  let T := nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S)
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0
  have hT := nativeGlobalSectionsReplacementTriangle_distinguished R X
    (nativeObjectSESFirstMap R X S)
  refine ShortComplex.exact_of_iso ?_ (H.homologySequence_exact₂ T hT (n : ℤ))
  exact ShortComplex.isoMk
    (nativeObjectDerivedTriangleFirstIso R X S n)
    (nativeObjectDerivedTriangleSecondIso R X S n)
    (nativeObjectDerivedTriangleThirdIso R X S hS n)
    (nativeObjectDerivedTriangleFirstMap_square R X S n).symm
    (nativeObjectDerivedTriangleSecondMap_square R X S hS n).symm

lemma nativeObjectDerivedGlobalSections_g_connecting
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).map S.g ≫
      nativeObjectDerivedGlobalSectionsConnecting R X S hS n = 0 := by
  let T := nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S)
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0
  have hT := nativeGlobalSectionsReplacementTriangle_distinguished R X
    (nativeObjectSESFirstMap R X S)
  apply (cancel_epi (nativeObjectDerivedTriangleSecondIso R X S n).hom).mp
  rw [← Category.assoc, ← nativeObjectDerivedTriangleSecondMap_square R X S hS n]
  rw [Category.assoc, nativeObjectDerivedConnecting_square]
  convert congrArg (fun a => a ≫ (nativeObjectDerivedTriangleFirstIso R X S (n+1)).hom)
      (H.comp_homologySequenceδ T hT (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega)) using 1
  all_goals try simp only [Category.assoc, comp_zero, zero_comp]
  all_goals rfl

lemma nativeObjectDerivedGlobalSections_connecting_f
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    nativeObjectDerivedGlobalSectionsConnecting R X S hS n ≫
      (nativeDerivedGlobalSections R X (n+1)).map S.f = 0 := by
  let T := nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S)
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0
  have hT := nativeGlobalSectionsReplacementTriangle_distinguished R X
    (nativeObjectSESFirstMap R X S)
  apply (cancel_epi (nativeObjectDerivedTriangleThirdIso R X S hS n).hom).mp
  rw [← Category.assoc, nativeObjectDerivedConnecting_square, Category.assoc,
    ← nativeObjectDerivedTriangleFirstMap_square]
  convert congrArg (fun a => a ≫ (nativeObjectDerivedTriangleSecondIso R X S (n+1)).hom)
      (H.homologySequenceδ_comp T hT (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega)) using 1
  all_goals try simp only [Category.assoc, comp_zero, zero_comp]
  all_goals rfl

lemma nativeObjectDerivedGlobalSections_exact_after_g
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk ((nativeDerivedGlobalSections R X n).map S.g)
      (nativeObjectDerivedGlobalSectionsConnecting R X S hS n)
      (nativeObjectDerivedGlobalSections_g_connecting R X S hS n)).Exact := by
  let T := nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S)
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0
  have hT := nativeGlobalSectionsReplacementTriangle_distinguished R X
    (nativeObjectSESFirstMap R X S)
  refine ShortComplex.exact_of_iso ?_
    (H.homologySequence_exact₃ T hT (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega))
  exact ShortComplex.isoMk
    (nativeObjectDerivedTriangleSecondIso R X S n)
    (nativeObjectDerivedTriangleThirdIso R X S hS n)
    (nativeObjectDerivedTriangleFirstIso R X S (n+1))
    (nativeObjectDerivedTriangleSecondMap_square R X S hS n).symm
    (nativeObjectDerivedConnecting_square R X S hS n)

lemma nativeObjectDerivedGlobalSections_exact_after_connecting
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk (nativeObjectDerivedGlobalSectionsConnecting R X S hS n)
      ((nativeDerivedGlobalSections R X (n+1)).map S.f)
      (nativeObjectDerivedGlobalSections_connecting_f R X S hS n)).Exact := by
  let T := nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S)
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0
  have hT := nativeGlobalSectionsReplacementTriangle_distinguished R X
    (nativeObjectSESFirstMap R X S)
  refine ShortComplex.exact_of_iso ?_
    (H.homologySequence_exact₁ T hT (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega))
  exact ShortComplex.isoMk
    (nativeObjectDerivedTriangleThirdIso R X S hS n)
    (nativeObjectDerivedTriangleFirstIso R X S (n+1))
    (nativeObjectDerivedTriangleSecondIso R X S (n+1))
    (nativeObjectDerivedConnecting_square R X S hS n)
    (nativeObjectDerivedTriangleFirstMap_square R X S (n+1)).symm

end CodexAIGC.MixedHodge.NativeModuleSheaves
