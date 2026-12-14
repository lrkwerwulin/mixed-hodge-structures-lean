import CodexAIGCClosedConstantStalkRank
import CodexAIGCFiniteClosedPushforward
import CodexAIGCConstantSheafScalarRestriction
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! SOURCE CANDIDATE, NOT NATIVE-CHECKED.
The actual stalk of a constant sheaf pushed along a finite disjoint closed
cover has one copy of the coefficient field for every sheet through the
point. All isomorphisms are induced by the actual finite-cover comparison,
the stalk functor, and restriction of the constant sheaf.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped BigOperators

namespace CodexAIGC.FiniteClosedConstantStalkRank
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04 ModuleSheafOpenPieces
attribute [local instance] Classical.propDecidable

variable (K : Type) [Field K] {A X : TopCat.{0}} (i : A ⟶ X)
    {ι : Type} [Fintype ι] (U : ι → Opens A)

abbrev stalk (x : X) : TopCat.Sheaf (ModuleCat K) X ⥤ ModuleCat K :=
  TopCat.Sheaf.forget (ModuleCat K) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat K) x

abbrev pieceSheaf (j : ι) : TopCat.Sheaf (ModuleCat K) X :=
  (TopCat.Sheaf.pushforward (ModuleCat K) i).obj
    ((piece K (U j)).obj (constantSheaf K A))

def pieceConstantStalkIso (j : ι) (x : X) :
    (stalk K x).obj (pieceSheaf K i U j) ≅
      ClosedConstantStalkRank.pushedStalk K (inclusion (U j) ≫ i)
        (ModuleCat.of K K) x := by
  let P := TopCat.Sheaf.pushforward (ModuleCat K) (inclusion (U j) ≫ i)
  change (stalk K x).obj (P.obj ((restriction K (U j)).obj (constantSheaf K A))) ≅
    (stalk K x).obj (P.obj (constantSheaf K (TopCat.of (U j))))
  exact (stalk K x).mapIso (P.mapIso (restrictConstantIso K (U j)))

def productStalkIso
    (hdisj : ∀ j k, j ≠ k → Disjoint (U j) (U k)) (hcov : (⨆ j, U j) = ⊤)
    (x : X) :
    moduleSheafStalk K
      ((TopCat.Sheaf.pushforward (ModuleCat K) i).obj (constantSheaf K A)) x ≅
        ModuleCat.of K (∀ j, (stalk K x).obj (pieceSheaf K i U j)) := by
  let H := stalk K x
  let B := pieceSheaf K i U
  letI : PreservesFiniteLimits H := by
    dsimp only [H, stalk]
    infer_instance
  letI : IsIso (FiniteClosedPushforward.comparison K i U (constantSheaf K A)) :=
    FiniteClosedPushforward.comparison_iso K i U hdisj hcov _
  exact H.mapIso (asIso (FiniteClosedPushforward.comparison K i U (constantSheaf K A))) ≪≫
    PreservesProduct.iso H B ≪≫ ModuleCat.piIsoPi (fun j => H.obj (B j))

theorem piece_finite
    (hi : ∀ j, IsClosedEmbedding (inclusion (U j) ≫ i).hom) (j : ι) (x : X) :
    Module.Finite K ((stalk K x).obj (pieceSheaf K i U j)) := by
  letI : Module.Finite K (ClosedConstantStalkRank.pushedStalk K
      (inclusion (U j) ≫ i) (ModuleCat.of K K) x) :=
    ClosedConstantStalkRank.pushed_finite K (inclusion (U j) ≫ i) (hi j)
      (ModuleCat.of K K) x
  let e := (pieceConstantStalkIso K i U j x).toLinearEquiv.symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem piece_finrank
    (hi : ∀ j, IsClosedEmbedding (inclusion (U j) ≫ i).hom) (j : ι) (x : X) :
    Module.finrank K ((stalk K x).obj (pieceSheaf K i U j)) =
      if x ∈ Set.range (inclusion (U j) ≫ i).hom then 1 else 0 :=
  (pieceConstantStalkIso K i U j x).toLinearEquiv.finrank_eq.trans
    (ClosedConstantStalkRank.constant_finrank K (inclusion (U j) ≫ i) (hi j) x)

theorem pushed_finite
    (hdisj : ∀ j k, j ≠ k → Disjoint (U j) (U k)) (hcov : (⨆ j, U j) = ⊤)
    (hi : ∀ j, IsClosedEmbedding (inclusion (U j) ≫ i).hom) (x : X) :
    Module.Finite K (moduleSheafStalk K
      ((TopCat.Sheaf.pushforward (ModuleCat K) i).obj (constantSheaf K A)) x) := by
  letI (j : ι) : Module.Finite K ((stalk K x).obj (pieceSheaf K i U j)) :=
    piece_finite K i U hi j x
  let e := (productStalkIso K i U hdisj hcov x).toLinearEquiv.symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem pushed_finrank_sum
    (hdisj : ∀ j k, j ≠ k → Disjoint (U j) (U k)) (hcov : (⨆ j, U j) = ⊤)
    (hi : ∀ j, IsClosedEmbedding (inclusion (U j) ≫ i).hom) (x : X) :
    Module.finrank K (moduleSheafStalk K
      ((TopCat.Sheaf.pushforward (ModuleCat K) i).obj (constantSheaf K A)) x) =
      ∑ j, if x ∈ Set.range (inclusion (U j) ≫ i).hom then 1 else 0 := by
  letI (j : ι) : Module.Finite K ((stalk K x).obj (pieceSheaf K i U j)) :=
    piece_finite K i U hi j x
  calc
    _ = Module.finrank K (∀ j, (stalk K x).obj (pieceSheaf K i U j)) :=
      (productStalkIso K i U hdisj hcov x).toLinearEquiv.finrank_eq
    _ = ∑ j, Module.finrank K ((stalk K x).obj (pieceSheaf K i U j)) :=
      Module.finrank_pi_fintype K
    _ = _ := Finset.sum_congr rfl (fun j _ => piece_finrank K i U hi j x)

theorem pushed_finrank_count
    (hdisj : ∀ j k, j ≠ k → Disjoint (U j) (U k)) (hcov : (⨆ j, U j) = ⊤)
    (hi : ∀ j, IsClosedEmbedding (inclusion (U j) ≫ i).hom) (x : X) :
    Module.finrank K (moduleSheafStalk K
      ((TopCat.Sheaf.pushforward (ModuleCat K) i).obj (constantSheaf K A)) x) =
      (Finset.univ.filter (fun j => x ∈ Set.range (inclusion (U j) ≫ i).hom)).card := by
  rw [pushed_finrank_sum K i U hdisj hcov hi x]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

end CodexAIGC.FiniteClosedConstantStalkRank

#print axioms CodexAIGC.FiniteClosedConstantStalkRank.pieceConstantStalkIso
#print axioms CodexAIGC.FiniteClosedConstantStalkRank.productStalkIso
#print axioms CodexAIGC.FiniteClosedConstantStalkRank.piece_finite
#print axioms CodexAIGC.FiniteClosedConstantStalkRank.piece_finrank
#print axioms CodexAIGC.FiniteClosedConstantStalkRank.pushed_finite
#print axioms CodexAIGC.FiniteClosedConstantStalkRank.pushed_finrank_sum
#print axioms CodexAIGC.FiniteClosedConstantStalkRank.pushed_finrank_count
