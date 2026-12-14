import CodexAIGCCoefficientPureGrothendieckGroup
import CodexAIGCFieldHodgeLinearCategory
import CodexAIGCFieldHodgeAdditivity
import CodexAIGCFieldMixedHodgeNumbers
import Mathlib.Algebra.BigOperators.Finprod

/-! The canonical finite weight-graded class of a mixed Hodge structure over
a real coefficient field, valued in the full coefficient pure Hodge K0.
The pure category admits all real multiweights; the graded class uses only
actual weight quotients and its finite support is a theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
open scoped BigOperators
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

namespace FieldMixedHodgeCat

/-- Exactness refers to the actual underlying coefficient field maps. -/
structure ShortExactData {X Y Z : FieldMixedHodgeCat.{u} K}
    (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  injective : Function.Injective f.linear
  exact : Function.Exact f.linear g.linear
  surjective : Function.Surjective g.linear

def weightGradedObject (X : FieldMixedHodgeCat.{u} K) (n : ℤ) :
    CoefficientHodgeCat.{u} K where
  carrier := ModuleCat.of K (X.hodge.weight.Graded n)
  hodge := X.hodge.graded n

def weightGradedFunctor (n : ℤ) : FieldMixedHodgeCat.{u} K ⥤ CoefficientHodgeCat.{u} K where
  obj X := weightGradedObject X n
  map f := f.graded n
  map_id X := by
    apply CoefficientHodgeMorphism.linear_ext
    exact gradedMap_id _ _
  map_comp f g := by
    apply CoefficientHodgeMorphism.linear_ext
    exact gradedMap_comp _ _ _ _ _ _ f.linear g.linear
      (fun _ hx => f.weight_preserves n ⟨_, hx, rfl⟩)
      (fun _ hx => f.weight_preserves (n-1) ⟨_, hx, rfl⟩)
      (fun _ hx => g.weight_preserves n ⟨_, hx, rfl⟩)
      (fun _ hx => g.weight_preserves (n-1) ⟨_, hx, rfl⟩)

theorem weightGraded_shortExact {X Y Z : FieldMixedHodgeCat.{u} K}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : ShortExactData f g) (n : ℤ) :
    CoefficientHodgeCat.ShortExactData K
      ((weightGradedFunctor n).map f) ((weightGradedFunctor n).map g) :=
  ⟨f.gradedLinear_injective h.injective n,
    f.gradedLinear_exact g h.exact n, g.gradedLinear_surjective h.surjective n⟩

def weightGradedClass (X : FieldMixedHodgeCat.{u} K) (n : ℤ) :
    CoefficientPureGrothendieckGroup.{u} K :=
  CoefficientPureGrothendieckGroup.objectClass K (weightGradedObject X n)

theorem weightGradedClass_zero_outside (X : FieldMixedHodgeCat.{u} K) (a b n : ℤ)
    (ha : X.hodge.weight.step a = ⊥) (hb : X.hodge.weight.step b = ⊤)
    (hn : n ≤ a ∨ b < n) : weightGradedClass X n = 0 := by
  letI : Subsingleton (weightGradedObject X n).carrier :=
    FieldMixedHodgeStructure.graded_subsingleton_outside X.hodge.weight a b n ha hb hn
  exact CoefficientPureGrothendieckGroup.objectClass_eq_zero_of_subsingleton K _

theorem weightGradedClass_hasFiniteSupport (X : FieldMixedHodgeCat.{u} K) :
    Function.HasFiniteSupport (weightGradedClass X) := by
  obtain ⟨a, b, ha, hb⟩ := X.hodge.weight.bounded
  apply (Set.finite_Ioc a b).subset
  intro n hn
  change weightGradedClass X n ≠ 0 at hn
  constructor <;> by_contra h
  · exact hn (weightGradedClass_zero_outside X a b n ha hb (Or.inl (by omega)))
  · exact hn (weightGradedClass_zero_outside X a b n ha hb (Or.inr (by omega)))

/-- The source's canonical sum of actual pure weight-graded classes. -/
def pureGrothendieckClass (X : FieldMixedHodgeCat.{u} K) :
    CoefficientPureGrothendieckGroup.{u} K := ∑ᶠ n, weightGradedClass X n

theorem pureGrothendieckClass_finite_sum (X : FieldMixedHodgeCat.{u} K) (a b : ℤ)
    (ha : X.hodge.weight.step a = ⊥) (hb : X.hodge.weight.step b = ⊤) :
    pureGrothendieckClass X = ∑ n ∈ Finset.Ioc a b, weightGradedClass X n := by
  classical
  apply finsum_eq_sum_of_support_subset
  intro n hn
  change weightGradedClass X n ≠ 0 at hn
  simp only [Finset.mem_coe, Finset.mem_Ioc]
  constructor <;> by_contra h
  · exact hn (weightGradedClass_zero_outside X a b n ha hb (Or.inl (by omega)))
  · exact hn (weightGradedClass_zero_outside X a b n ha hb (Or.inr (by omega)))

theorem pureGrothendieckClass_iso {X Y : FieldMixedHodgeCat.{u} K} (e : X ≅ Y) :
    pureGrothendieckClass X = pureGrothendieckClass Y := by
  apply finsum_congr
  intro n
  exact CoefficientPureGrothendieckGroup.objectClass_iso K
    ((weightGradedFunctor n).mapIso e)

/-- III-6 over an arbitrary real coefficient field, using the actual pure K0. -/
theorem pureGrothendieckClass_shortExact {X Y Z : FieldMixedHodgeCat.{u} K}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : ShortExactData f g) :
    pureGrothendieckClass Y = pureGrothendieckClass X + pureGrothendieckClass Z := by
  change (∑ᶠ n, weightGradedClass Y n) =
    (∑ᶠ n, weightGradedClass X n) + (∑ᶠ n, weightGradedClass Z n)
  calc
    (∑ᶠ n, weightGradedClass Y n) =
        ∑ᶠ n, (weightGradedClass X n + weightGradedClass Z n) := by
      apply finsum_congr
      intro n
      exact CoefficientPureGrothendieckGroup.objectClass_shortExact K _ _
        (weightGraded_shortExact f g h n)
    _ = _ := finsum_add_distrib (weightGradedClass_hasFiniteSupport X)
      (weightGradedClass_hasFiniteSupport Z)

end FieldMixedHodgeCat
end CodexAIGC.MixedHodge
