import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-
SPDX-License-Identifier: Apache-2.0
Proofs adapted from AxiomMath/Stacks, commit c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/Topology/Sheaves/ClopenDecompositionSections.lean.
The disjoint-open-cover argument is used for sheaves of ModuleCat R.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u

namespace CodexAIGC.Stacks.ClopenModule

variable (R : Type u) [Ring R]

variable {X : TopCat.{u}} (F : TopCat.Sheaf (ModuleCat.{u} R) X) {ι : Type}
  (U : ι → Opens X) (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hcov : (⨆ i, U i) = ⊤)
  (G : ι → TopCat.Sheaf (ModuleCat.{u} R) X) (φ : ∀ i, F ⟶ G i)

include hdisj in
/-- Sections over the intersection of two different pieces are unique: the intersection is
empty. -/
theorem subsingleton_inter (W : Opens X) {i j : ι} (hij : i ≠ j) :
    Subsingleton (ToType (F.obj.obj (op ((W ⊓ U i) ⊓ (W ⊓ U j))))) := by
  have h : (W ⊓ U i) ⊓ (W ⊓ U j) = ⊥ :=
    (Disjoint.mono inf_le_right inf_le_right (hdisj i j hij)).eq_bot
  have hZ := (isZero_zero (ModuleCat.{u} R)).of_iso
    (HasZeroObject.zeroIsoIsTerminal (TopCat.Sheaf.isTerminalOfEqEmpty F h)).symm
  have hz : ∀ a : ToType (F.obj.obj (op ((W ⊓ U i) ⊓ (W ⊓ U j)))), a = 0 := fun a => by
    simpa using ConcreteCategory.congr_hom (hZ.eq_of_src (𝟙 _) 0) a
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

include hcov in
/-- An open `W` is covered by its intersections with the pieces `U i`. -/
theorem le_iSup_inf (W : Opens X) : W ≤ ⨆ i, W ⊓ U i := by
  rw [← inf_iSup_eq, hcov, inf_top_eq]

include hdisj hcov in
/-- **Sections along a decomposition into disjoint open subsets.** If every `G i` only sees `U i`
and `φ i` is bijective over the opens of `U i`, then `F(W) ⟶ ∏ᵢ G i (W)` is bijective. -/
theorem bijective_sections
    (hG : ∀ i (W : Opens X), Function.Bijective
      ((G i).obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op))
    (hφ : ∀ i (W : Opens X), W ≤ U i → Function.Bijective ((φ i).hom.app (op W)))
    (W : Opens X) :
    Function.Bijective (fun x : ToType (F.obj.obj (op W)) => fun i => (φ i).hom.app (op W) x) := by
  have hnat : ∀ i (x : ToType (F.obj.obj (op W))),
      (G i).obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op ((φ i).hom.app (op W) x) =
        (φ i).hom.app (op (W ⊓ U i)) (F.obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op x) :=
    fun i x => (ConcreteCategory.congr_hom ((φ i).hom.naturality
      (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op) x).symm
  constructor
  · intro x y hxy
    refine TopCat.Sheaf.eq_of_locally_eq' F (fun i => W ⊓ U i) W
      (fun i => homOfLE inf_le_left) (le_iSup_inf U hcov W) x y fun i => ?_
    refine (hφ i (W ⊓ U i) inf_le_right).1 ?_
    rw [← hnat, ← hnat]
    exact congrArg _ (congrFun hxy i)
  · intro g
    choose s hs using fun i => (hφ i (W ⊓ U i) inf_le_right).2
      ((G i).obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op (g i))
    have hcomp : TopCat.Presheaf.IsCompatible F.obj (fun i => W ⊓ U i) s := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rfl
      · exact (subsingleton_inter R F U hdisj W hij).elim _ _
    obtain ⟨x, hx, -⟩ := TopCat.Sheaf.existsUnique_gluing' F (fun i => W ⊓ U i) W
      (fun i => homOfLE inf_le_left) (le_iSup_inf U hcov W) s hcomp
    refine ⟨x, funext fun i => (hG i W).1 ?_⟩
    rw [hnat, hx i, hs i]


end CodexAIGC.Stacks.ClopenModule
