import CodexAIGCPetersSteenbrinkCh04GysinHodge

/-! Theorem 4.25 and (IV-8): actual fixed and variable cohomology,
with the independent correction of the printed target Tate sign in (2). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def hyperplaneDivisor {X : ProjectiveVariety} (Y : HyperplaneSection X) :
    SmoothDivisorEmbedding Y.inclusion := ⟨Y.closed,Y.codimension⟩

def fixedHyperplaneCohomology {X : ProjectiveVariety} (Y : HyperplaneSection X) (k : ℤ) :=
  LinearMap.range (ordinaryContinuousPullback ℚ Y.inclusion.analyticMap k).hom

def variableHyperplaneCohomology {X : ProjectiveVariety} (Y : HyperplaneSection X) (k : ℤ) :=
  LinearMap.ker (gysinInteger Y.inclusion (hyperplaneDivisor Y) k).hom

def fixedHyperplaneMHS {X : ProjectiveVariety} (Y : HyperplaneSection X) (k : ℤ) :=
  image (varietyHodgePullback Y.inclusion k)

def variableHyperplaneMHS {X : ProjectiveVariety} (Y : HyperplaneSection X) (k : ℤ) :=
  FieldMixedHodgeCat.kernelObject (gysinHodgeMap Y.inclusion (hyperplaneDivisor Y) k)

theorem hyperplane_fixed_range {X : ProjectiveVariety} (Y : HyperplaneSection X) (k : ℤ) :
    LinearMap.range (image.ι (varietyHodgePullback Y.inclusion k)).linear =
      fixedHyperplaneCohomology Y k := by sorry

theorem theorem_4_25_1 (X : ProjectiveVariety) (Y : HyperplaneSection X) (n : ℕ)
    (hn : X.variety.analytic.dimension=n+1) (k : ℕ) (hk : k<n) :
    IsIso (varietyHodgePullback Y.inclusion k) := by sorry

/-- Correct target is (+1), equivalently the domain is twisted by (-1).
The printed target (-1) cannot have weight k; see the independent issues file. -/
theorem theorem_4_25_2 (X : ProjectiveVariety) (Y : HyperplaneSection X) (n : ℕ)
    (hn : X.variety.analytic.dimension=n+1) (k : ℕ) (hk : n<k) :
    IsIso (gysinHodgeMap Y.inclusion (hyperplaneDivisor Y) k) := by sorry

theorem hyperplane_middle_injective (X : ProjectiveVariety) (Y : HyperplaneSection X)
    (n : ℕ) (hn : X.variety.analytic.dimension=n+1) :
    Function.Injective (ordinaryContinuousPullback ℚ Y.inclusion.analyticMap n).hom := by sorry

theorem theorem_4_25_3_fixed (X : ProjectiveVariety) (Y : HyperplaneSection X)
    (n : ℕ) (hn : X.variety.analytic.dimension=n+1) :
    IsIso (factorThruImage (varietyHodgePullback Y.inclusion n)) := by sorry

theorem theorem_4_25_3_subspaces (X : ProjectiveVariety) (Y : HyperplaneSection X)
    (n : ℕ) (hn : X.variety.analytic.dimension=n+1) :
    IsCompl (fixedHyperplaneCohomology Y n) (variableHyperplaneCohomology Y n) := by sorry

/-- (IV-8) as an actual MHS isomorphism, normalized by the two natural
inclusions. Since Y is smooth projective, all three terms are pure weight n. -/
theorem theorem_4_25_3 (X : ProjectiveVariety) (Y : HyperplaneSection X)
    (n : ℕ) (hn : X.variety.analytic.dimension=n+1) :
    ∃ e : varietyMHSCat Y.variety n ≅
      FieldMixedHodgeCat.productObject (fixedHyperplaneMHS Y n) (variableHyperplaneMHS Y n),
      ∀ a b, e.inv.linear (a,b) =
        (image.ι (varietyHodgePullback Y.inclusion n)).linear a +
          (FieldMixedHodgeCat.kernelArrow
            (gysinHodgeMap Y.inclusion (hyperplaneDivisor Y) n)).linear b := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
