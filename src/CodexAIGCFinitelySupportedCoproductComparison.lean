import CodexAIGCCoproductZeroOutsideSubsetIso
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! Prepared and unverified: an actual functor has a genuine coproduct
comparison on a family zero outside a subset whenever it preserves the
coproduct of the subset. A finite-support application will supply that
preservation from finite coproducts; no infinite preservation is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C D J : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (A : J → C) (s : Set J)
  [HasCoproduct A] [HasCoproduct (fun j : s => A j.val)]
  [HasCoproduct (fun j => F.obj (A j))]
  [HasCoproduct (fun j : s => F.obj (A j.val))]
  [PreservesColimit (Discrete.functor (fun j : s => A j.val)) F]

def supportedCoproductComparisonIso (h : ∀ j, j ∉ s → IsZero (A j)) :
    F.obj (∐ A) ≅ ∐ (fun j => F.obj (A j)) :=
  F.mapIso (coproductZeroOutsideSubsetIso A s h) ≪≫
    PreservesCoproduct.iso F (fun j : s => A j.val) ≪≫
      (coproductZeroOutsideSubsetIso (fun j => F.obj (A j)) s
        (fun j hj => F.map_isZero (h j hj))).symm

lemma supportedCoproductComparisonIso_inv (h : ∀ j, j ∉ s → IsZero (A j)) :
    (supportedCoproductComparisonIso F A s h).inv = sigmaComparison F A := by
  classical
  apply Sigma.hom_ext
  intro j
  by_cases hj : j ∈ s
  · simp only [supportedCoproductComparisonIso, Iso.trans_inv, Iso.symm_inv,
      Functor.mapIso_inv, coproductZeroOutsideSubsetIso, Category.assoc]
    rw [subsetCoproductProjection_ι_assoc _ s j hj, PreservesCoproduct.inv_hom,
      ι_comp_sigmaComparison_assoc, ← CategoryTheory.Functor.map_comp,
      subsetCoproductInclusion_ι, ι_comp_sigmaComparison]
  · exact (F.map_isZero (h j hj)).eq_of_src _ _

theorem supportedSigmaComparison_isIso (h : ∀ j, j ∉ s → IsZero (A j)) :
    IsIso (sigmaComparison F A) := by
  rw [← supportedCoproductComparisonIso_inv F A s h]
  infer_instance

theorem preservesSupportedCoproduct (h : ∀ j, j ∉ s → IsZero (A j)) :
    PreservesColimit (Discrete.functor A) F := by
  letI := supportedSigmaComparison_isIso F A s h
  exact PreservesCoproduct.of_iso_comparison F A

end CodexAIGC.MixedHodge.ExactFunctorFiltrations
