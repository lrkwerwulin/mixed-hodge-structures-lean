import CodexAIGCPetersSteenbrinkCh05Sec05SupportedHodgeEuler
import CodexAIGCPetersSteenbrinkCh05Sec05CanonicalRelativeBoundary

/-!
# Peters–Steenbrink V–18 with specified comparisons and MHS maps

The compactification-pair carrier is actual relative singular cohomology,
whereas Sec03.Betti is actual derived constant-sheaf cohomology. The two
families of comparison isomorphisms below explicitly bridge those models.
The canonical cone maps determine all three arrows after transport.

Finite support of the ambient and boundary Betti cohomology implies an
explicit finite support of the relative carrier. The Euler difference
theorem assumes MHS compatibility of the three specified maps; its proof
is deferred. It does not assume an Euler identity or a degreewise K0
identity as input. Geometric comparison and canonical-MHS realization
remain the separate tasks that discharge these explicit hypotheses.

-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

variable {U : ComplexVariety} {AU : Analytification U}

/-- The actual relative-to-ambient projection, transported to the existing
derived constant-sheaf Betti carrier by the specified comparison. -/
def compactificationPairToAmbientBetti
    (C : AlgebraicCompactification U AU)
    (eX : ∀ n : ℤ, (singularCochains C.ambientAn.space).homology n ≅
      Betti C.ambient C.ambientAn n)
    (n : ℤ) : compactSupportBetti C n ⟶ Betti C.ambient C.ambientAn n :=
  relativeToAbsolute C.boundaryInclusion.analytic n ≫ (eX n).hom

/-- The actual ambient-to-boundary singular restriction, conjugated by
the two specified comparison isomorphisms. -/
def compactificationAmbientToBoundaryBetti
    (C : AlgebraicCompactification U AU)
    (eX : ∀ n : ℤ, (singularCochains C.ambientAn.space).homology n ≅
      Betti C.ambient C.ambientAn n)
    (eT : ∀ n : ℤ, (singularCochains C.boundaryAn.space).homology n ≅
      Betti C.boundary C.boundaryAn n)
    (n : ℤ) : Betti C.ambient C.ambientAn n ⟶
      Betti C.boundary C.boundaryAn n :=
  (eX n).inv ≫ relativeOrdinaryRestriction C.boundaryInclusion.analytic n ≫
    (eT n).hom

/-- The specified cone connecting map, transported from the existing
boundary Betti carrier. Its target has cohomological degree n+1. -/
def compactificationBoundaryToPairBetti
    (C : AlgebraicCompactification U AU)
    (eT : ∀ n : ℤ, (singularCochains C.boundaryAn.space).homology n ≅
      Betti C.boundary C.boundaryAn n)
    (n : ℤ) : Betti C.boundary C.boundaryAn n ⟶ compactSupportBetti C (n+1) :=
  (eT n).inv ≫ canonicalRelativeBoundary C.boundaryInclusion.analytic n

/-- MHS compatibility of all three specified arrows, for fixed structures
on the three actual cohomology carriers. No connecting map is freely chosen. -/
def CompactificationPairMHSCompatibility
    (C : AlgebraicCompactification U AU)
    (eX : ∀ n : ℤ, (singularCochains C.ambientAn.space).homology n ≅
      Betti C.ambient C.ambientAn n)
    (eT : ∀ n : ℤ, (singularCochains C.boundaryAn.space).homology n ≅
      Betti C.boundary C.boundaryAn n)
    (HC : ∀ n : ℤ, MixedStructureOnRelative C.boundaryInclusion n)
    (HX : ∀ n : ℤ, MixedStructureOnBetti C.ambient C.ambientAn n)
    (HT : ∀ n : ℤ, MixedStructureOnBetti C.boundary C.boundaryAn n) : Prop :=
  ∀ n : ℤ,
    letI := (HC n).finite
    letI := (HX n).finite
    letI := (HT n).finite
    letI := (HC (n+1)).finite
    (∃ f : FieldMixedHodgeMorphism (HC n).mixed (HX n).mixed,
      f.linear = (compactificationPairToAmbientBetti C eX n).hom) ∧
    (∃ f : FieldMixedHodgeMorphism (HX n).mixed (HT n).mixed,
      f.linear = (compactificationAmbientToBoundaryBetti C eX eT n).hom) ∧
    (∃ f : FieldMixedHodgeMorphism (HT n).mixed (HC (n+1)).mixed,
      f.linear = (compactificationBoundaryToPairBetti C eT n).hom)

/-- Actual finite support of H^n(X) and H^n(T) implies support of H^n(X,T)
in S_X union (S_T+1), by exactness at the relative carrier. This conclusion
requires no MHS compatibility. It inherits the existing cone-LES proof. -/
theorem compactSupportBettiSupportedIn_of_betti_support
    (C : AlgebraicCompactification U AU)
    (eX : ∀ n : ℤ, (singularCochains C.ambientAn.space).homology n ≅
      Betti C.ambient C.ambientAn n)
    (eT : ∀ n : ℤ, (singularCochains C.boundaryAn.space).homology n ≅
      Betti C.boundary C.boundaryAn n)
    (sX sT : Finset ℤ)
    (hX : SupportsCohomology C.ambient C.ambientAn sX)
    (hT : SupportsCohomology C.boundary C.boundaryAn sT) :
    CompactSupportBettiSupportedIn C (sX ∪ sT.image (fun n : ℤ => n+1)) := by
  classical
  intro n hn
  have hnX : n ∉ sX := by
    intro h
    exact hn (Finset.mem_union.mpr (Or.inl h))
  have hnT : n-1 ∉ sT := by
    intro h
    apply hn
    apply Finset.mem_union.mpr
    exact Or.inr (Finset.mem_image.mpr ⟨n-1, h, by omega⟩)
  have hnX' : (n-1)+1 ∉ sX := by
    simpa only [sub_add_cancel] using hnX
  letI : Subsingleton (Betti C.ambient C.ambientAn ((n-1)+1)) :=
    ModuleCat.subsingleton_of_isZero (hX ((n-1)+1) hnX')
  letI : Subsingleton (Betti C.boundary C.boundaryAn (n-1)) :=
    ModuleCat.subsingleton_of_isZero (hT (n-1) hnT)
  letI : Subsingleton ((singularCochains C.ambientAn.space).homology ((n-1)+1)) :=
    ⟨fun x y => (eX ((n-1)+1)).toLinearEquiv.injective (Subsingleton.elim _ _)⟩
  letI : Subsingleton ((singularCochains C.boundaryAn.space).homology (n-1)) :=
    ⟨fun x y => (eT (n-1)).toLinearEquiv.injective (Subsingleton.elim _ _)⟩
  have hexact :=
    (proposition_5_46_canonical_exact C.boundaryInclusion.analytic (n-1)).2.2
  have hrelative :
      Subsingleton (relativeSingularCohomology C.boundaryInclusion.analytic ((n-1)+1)) := by
    have hz : ∀ x : relativeSingularCohomology C.boundaryInclusion.analytic ((n-1)+1),
        x = 0 := by
      intro x
      obtain ⟨y, hy⟩ := (hexact x).mp (Subsingleton.elim _ _)
      have hyzero : y = 0 := Subsingleton.elim _ _
      rw [hyzero, map_zero] at hy
      exact hy.symm
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  simpa only [sub_add_cancel] using hrelative

/-- Existence of finite supports for the two actual Betti cohomologies
implies finite support for the actual compactification-pair cohomology. -/
theorem compactSupportBettiHasFiniteSupport_of_betti_support
    (C : AlgebraicCompactification U AU)
    (eX : ∀ n : ℤ, (singularCochains C.ambientAn.space).homology n ≅
      Betti C.ambient C.ambientAn n)
    (eT : ∀ n : ℤ, (singularCochains C.boundaryAn.space).homology n ≅
      Betti C.boundary C.boundaryAn n)
    (hX : ∃ sX : Finset ℤ, SupportsCohomology C.ambient C.ambientAn sX)
    (hT : ∃ sT : Finset ℤ, SupportsCohomology C.boundary C.boundaryAn sT) :
    CompactSupportBettiHasFiniteSupport C := by
  obtain ⟨sX, hX⟩ := hX
  obtain ⟨sT, hT⟩ := hT
  exact ⟨sX ∪ sT.image (fun n : ℤ => n+1),
    compactSupportBettiSupportedIn_of_betti_support C eX eT sX sT hX hT⟩

/-- The full Euler difference identity underlying formula (V–18), under
explicit comparisons, actual Betti supports, and MHS compatibility of the
specified cone LES. The relative support is derived from these inputs.
The deferred proof is the alternating K0 sum of this finite exact MHS
sequence, using existing pureGrothendieckClass_shortExact additivity. -/
theorem formula_V_18_of_betti_comparisons
    (C : AlgebraicCompactification U AU)
    (eX : ∀ n : ℤ, (singularCochains C.ambientAn.space).homology n ≅
      Betti C.ambient C.ambientAn n)
    (eT : ∀ n : ℤ, (singularCochains C.boundaryAn.space).homology n ≅
      Betti C.boundary C.boundaryAn n)
    (HC : ∀ n : ℤ, MixedStructureOnRelative C.boundaryInclusion n)
    (HX : ∀ n : ℤ, MixedStructureOnBetti C.ambient C.ambientAn n)
    (HT : ∀ n : ℤ, MixedStructureOnBetti C.boundary C.boundaryAn n)
    (sX sT : Finset ℤ)
    (hX : SupportsCohomology C.ambient C.ambientAn sX)
    (hT : SupportsCohomology C.boundary C.boundaryAn sT)
    (hMHS : CompactificationPairMHSCompatibility C eX eT HC HX HT) :
    compactSupportHodgeEuler C HC (sX ∪ sT.image (fun n : ℤ => n+1)) =
      hodgeGrothendieckEuler C.ambient C.ambientAn HX sX -
        hodgeGrothendieckEuler C.boundary C.boundaryAn HT sT := by
  sorry

/-- The same difference formula on any valid relative support, by the
already established support-independence theorem for the fixed MHS. -/
theorem formula_V_18_on_any_relative_support
    (C : AlgebraicCompactification U AU)
    (eX : ∀ n : ℤ, (singularCochains C.ambientAn.space).homology n ≅
      Betti C.ambient C.ambientAn n)
    (eT : ∀ n : ℤ, (singularCochains C.boundaryAn.space).homology n ≅
      Betti C.boundary C.boundaryAn n)
    (HC : ∀ n : ℤ, MixedStructureOnRelative C.boundaryInclusion n)
    (HX : ∀ n : ℤ, MixedStructureOnBetti C.ambient C.ambientAn n)
    (HT : ∀ n : ℤ, MixedStructureOnBetti C.boundary C.boundaryAn n)
    (sC sX sT : Finset ℤ)
    (hC : CompactSupportBettiSupportedIn C sC)
    (hX : SupportsCohomology C.ambient C.ambientAn sX)
    (hT : SupportsCohomology C.boundary C.boundaryAn sT)
    (hMHS : CompactificationPairMHSCompatibility C eX eT HC HX HT) :
    compactSupportHodgeEuler C HC sC =
      hodgeGrothendieckEuler C.ambient C.ambientAn HX sX -
        hodgeGrothendieckEuler C.boundary C.boundaryAn HT sT := by
  calc
    compactSupportHodgeEuler C HC sC =
        compactSupportHodgeEuler C HC (sX ∪ sT.image (fun n : ℤ => n+1)) :=
      compactSupportHodgeEuler_support_independent C HC sC
        (sX ∪ sT.image (fun n : ℤ => n+1)) hC
        (compactSupportBettiSupportedIn_of_betti_support C eX eT sX sT hX hT)
    _ = _ := formula_V_18_of_betti_comparisons C eX eT HC HX HT sX sT hX hT hMHS

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
