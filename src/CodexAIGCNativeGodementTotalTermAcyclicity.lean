import CodexAIGCNativeAcyclicFiniteSupportCoproducts
import CodexAIGCNativeGodementObjectComputation
import CodexAIGCNativeGodementIntegerTotal
import Mathlib.Data.Int.Interval

/-! Prepared, unverified: each total Godement term has actual finite
nonzero diagonal support, hence is Γ-acyclic. This is independent of the
separate total augmentation quasi-isomorphism proof. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

private abbrev GodementDiagonal (n : ℤ) :=
  (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) ⁻¹' {n}

private def godementDiagonalSupport (d n : ℤ) : Finset (GodementDiagonal n) := by
  classical
  exact (Finset.Icc d n).attach.image (fun (i : {i // i ∈ Finset.Icc d n}) =>
    (⟨(i.1,n-i.1), by change i.1+(n-i.1)=n; omega⟩ : GodementDiagonal n))

lemma nativeGodementTotalTerm_acyclic
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] (n : ℤ) :
    NativeGlobalSectionsAcyclic R X
      (((NativeGodement.totalResolutionFunctor R X).obj K).X n) := by
  classical
  let B := (NativeGodement.integerBicomplexFunctor R X).obj K
  let A : GodementDiagonal n → ModuleSheaf R X := fun i => (B.X i.1.1).X i.1.2
  letI : HasCoproduct A := by
    change HasCoproduct (B.toGradedObject.mapObjFun
      (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) n)
    exact NativeGodement.integerBicomplex_hasTotal R X B n
  let s := godementDiagonalSupport d n
  change NativeGlobalSectionsAcyclic R X (∐ A)
  apply nativeGlobalSectionsAcyclic_finiteSupportCoproduct R X A s
  · intro i hi
    have hsum : i.1.1+i.1.2=n := i.2
    have hout : i.1.1 < d ∨ i.1.2 < 0 := by
      by_contra h
      have hh : i.1.1 ∈ Finset.Icc d n := by
        simp only [Finset.mem_Icc]
        omega
      apply hi
      change i ∈ (Finset.Icc d n).attach.image _
      apply Finset.mem_image.mpr
      refine ⟨⟨i.1.1,hh⟩, Finset.mem_attach _ _, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · dsimp
        omega
    rcases hout with hh | hv
    · exact NativeGodement.integerBicomplex_term_isZero_of_horizontal R X K _ _
        (K.isZero_of_isStrictlyGE d _ hh)
    · exact CochainComplex.isZero_of_isStrictlyGE (B.X i.1.1) 0 _ hv
  · intro i _
    exact nativeGodementObjectTerm_acyclic R X (K.X i.1.1) i.1.2

end CodexAIGC.MixedHodge.NativeModuleSheaves
