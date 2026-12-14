import CodexAIGCPureAbelian
import CodexAIGCMixedGrothendieckWeights
import Mathlib.CategoryTheory.Pi.Basic

/-! Finite-support families of actual rational pure Hodge structures of varying
weights. Their direct-sum realization and K0 comparison are separate theorems. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory

structure FinitePureGradedCat where
  piece : ∀ k : ℤ, PureHodgeCat.{u} k
  support : Finset ℤ
  outside_zero : ∀ k, k ∉ support → Subsingleton (piece k).carrier

namespace FinitePureGradedCat

instance : Category FinitePureGradedCat.{u} where
  Hom X Y := ∀ k, X.piece k ⟶ Y.piece k
  id X k := 𝟙 (X.piece k)
  comp f g k := f k ≫ g k
  id_comp f := by funext k; exact Category.id_comp _
  comp_id f := by funext k; exact Category.comp_id _
  assoc f g h := by funext k; exact Category.assoc _ _ _

def evaluation (k : ℤ) : FinitePureGradedCat.{u} ⥤ PureHodgeCat.{u} k where
  obj X := X.piece k
  map f := f k

def zeroObject : FinitePureGradedCat.{u} where
  piece k := PureHodgeCat.zeroObject k
  support := ∅
  outside_zero _ _ := inferInstance

/-- An actual short-exact family has actual rational short-exact maps at each weight. -/
structure ShortExactData {X Y Z : FinitePureGradedCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  injective : ∀ k, Function.Injective (f k).linear
  exact : ∀ k, Function.Exact (f k).linear (g k).linear
  surjective : ∀ k, Function.Surjective (g k).linear

theorem graded_subsingleton_outside {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : IncreasingFiltration ℚ V) (a b k : ℤ) (ha : W.step a = ⊥) (hb : W.step b = ⊤)
    (hk : k ≤ a ∨ b < k) : Subsingleton (W.Graded k) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply eq_top_iff.mpr
  intro x _
  change (x : V) ∈ W.step (k-1)
  cases hk with
  | inl h =>
    have hx : (x : V) ∈ (⊥ : Submodule ℚ V) := by
      rw [← ha]; exact W.monotone h x.property
    have hx0 : (x : V) = 0 := hx
    rw [hx0]
    exact Submodule.zero_mem _
  | inr h =>
    exact W.monotone (show b ≤ k-1 by omega) (by rw [hb]; trivial)

def gradedPiece (X : MixedHodgeCat.{u}) (k : ℤ) : PureHodgeCat.{u} k where
  carrier := ModuleCat.of ℚ (X.hodge.weight.Graded k)
  hodge := X.hodge.graded k

def gradedObject (X : MixedHodgeCat.{u}) : FinitePureGradedCat.{u} := by
  let a := Classical.choose X.hodge.weight.bounded
  let b := Classical.choose (Classical.choose_spec X.hodge.weight.bounded)
  have hab := Classical.choose_spec (Classical.choose_spec X.hodge.weight.bounded)
  refine { piece := gradedPiece X, support := Finset.Ioc a b, outside_zero := ?_ }
  intro k hk
  apply graded_subsingleton_outside X.hodge.weight a b k hab.1 hab.2
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hk
  exact hk

def gradedMap {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) : gradedObject X ⟶ gradedObject Y :=
  fun k => f.graded k

def gradedFunctor : MixedHodgeCat.{u} ⥤ FinitePureGradedCat.{u} where
  obj := gradedObject
  map := gradedMap
  map_id X := by funext k; exact MixedHodgeMorphism.graded_id X.hodge k
  map_comp f g := by funext k; exact MixedHodgeMorphism.graded_comp g f k

theorem gradedMap_shortExact {X Y Z : MixedHodgeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : MixedHodgeCat.ShortExactData f g) : ShortExactData (gradedMap f) (gradedMap g) where
  injective k := f.gradedLinear_injective h.injective k
  exact k := f.gradedLinear_exact g h.exact k
  surjective k := g.gradedLinear_surjective h.surjective k

end FinitePureGradedCat
end CodexAIGC.MixedHodge
