import CodexAIGCRationalizedMixedGrothendieckGroup
import CodexAIGCCanonicalRationalization
import CodexAIGCMixedPureGrothendieckComparison

/-! The retained-coefficient form of Corollary 3.9 uses the exact
subcategory of Hodge structures whose weights split over R⊗ℚ.
Torsion objects are retained on both sides. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01

open CategoryTheory

variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
local notation "L" => CanonicalRationalization.Carrier R
local notation "e" => CanonicalRationalization.identification R
private abbrev MHS := RationalizedMixedHodgeCat.{0} R L e

/-- A pure family on a finite R-module is represented by a mixed
structure whose weight decomposition is split over the coefficient
field and whose F filtration is the sum of the induced filtrations. -/
def RationallySplitWeights : ObjectProperty (MHS R) := fun A =>
  ∃ V : ℤ → Submodule L (L ⊗[R] A.carrier),
    DirectSum.IsInternal V ∧
    (∀ n : ℤ, A.hodge.weight.step n = ⨆ m : {m : ℤ // m ≤ n}, V m) ∧
    ∀ p : ℤ, A.hodge.fieldHodge.hodge.step p =
      ⨆ m : ℤ, A.hodge.fieldHodge.hodge.step p ⊓ (V m).baseChange ℂ

abbrev SplitPureHodgeCat := (RationallySplitWeights R).FullSubcategory

def splitPureShortExact {A B C : SplitPureHodgeCat R} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  RationalizedMixedHodgeCat.ShortExactData R L e f.hom g.hom

abbrev SplitPureGrothendieckGroup :=
  PresentedGrothendieckGroup (SplitPureHodgeCat R) (splitPureShortExact R)

def splitPureK0Map : SplitPureGrothendieckGroup R →+ RationalizedMixedGrothendieckGroup R L e :=
  PresentedGrothendieckGroup.lift _ _ {
    value := fun A => RationalizedMixedGrothendieckGroup.objectClass R L e A.obj
    iso := fun i => RationalizedMixedGrothendieckGroup.objectClass_iso R L e
      ((RationallySplitWeights R).ι.mapIso i)
    shortExact := fun f g h =>
      RationalizedMixedGrothendieckGroup.objectClass_shortExact R L e f.hom g.hom h }

/-- Corollary 3.9, with the original coefficient modules and the
actual split pure exact category. The forward map is induced by the
inclusion of the pure exact category. -/
theorem corollary_3_9_splitPureK0 : Function.Bijective (splitPureK0Map R) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01
