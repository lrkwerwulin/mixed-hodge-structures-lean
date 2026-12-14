import CodexAIGCPetersSteenbrinkCh05Sec05EuclideanCompactificationNaturality
import CodexAIGCFieldGradedPureGrothendieck

/-!
# Peters–Steenbrink V, 5.54: transport along a specified MHS isomorphism

The existing Proposition554Goal contains both the weight bounds and MHS
compatibility of the actual compact-support-to-ordinary map. Both parts
are transported here between fixed structures. The target structure on
ordinary cohomology is also fixed.

The hypotheses are a genuine isomorphism in FieldMixedHodgeCat and an
equality involving its underlying map and the existing toOrdinary arrows.
Neither existence of such an MHS isomorphism nor compatibility of arbitrary
mixed structures is asserted. The weight argument reuses the existing
weightGradedFunctor; no new category or alternative goal is introduced.

Compilation and transitive proof status are recorded separately in the
accompanying validation receipts.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

section WeightComparison

variable {U : ComplexVariety} {AU : Analytification U}
  {C D : AlgebraicCompactification U AU} {n : ℤ}

/-- A weight occurs in one fixed relative MHS exactly when it occurs in
an isomorphic one. The existing weight-graded functor sends the supplied
MHS isomorphism to an isomorphism of the actual graded carriers. -/
theorem relativeWeightOccurs_iff_of_mhs_iso
    (HC : MixedStructureOnRelative C.boundaryInclusion n)
    (HD : MixedStructureOnRelative D.boundaryInclusion n)
    (e : compactSupportMixedObject (C := C) (k := n) HC ≅
      compactSupportMixedObject (C := D) (k := n) HD)
    (m : ℤ) : RelativeWeightOccurs HC m ↔ RelativeWeightOccurs HD m := by
  letI := HC.finite
  letI := HD.finite
  let XC := compactSupportMixedObject (C := C) (k := n) HC
  let XD := compactSupportMixedObject (C := D) (k := n) HD
  let WC := FieldMixedHodgeCat.weightGradedObject XC m
  let WD := FieldMixedHodgeCat.weightGradedObject XD m
  let eW : WC ≅ WD := (FieldMixedHodgeCat.weightGradedFunctor m).mapIso e
  have hleft : Function.LeftInverse eW.inv.linear eW.hom.linear := by
    intro x
    exact congrArg (fun q : WC ⟶ WC => q.linear x) eW.hom_inv_id
  have hright : Function.LeftInverse eW.hom.linear eW.inv.linear := by
    intro x
    exact congrArg (fun q : WD ⟶ WD => q.linear x) eW.inv_hom_id
  change (¬ Subsingleton (HC.mixed.weight.Graded m)) ↔
    (¬ Subsingleton (HD.mixed.weight.Graded m))
  constructor
  · intro hC hD
    apply hC
    refine ⟨fun x y => hleft.injective ?_⟩
    exact hD.elim _ _
  · intro hD hC
    apply hD
    refine ⟨fun x y => hright.injective ?_⟩
    exact hC.elim _ _

end WeightComparison

namespace EuclideanCompactification

variable {U : ComplexVariety} {AU : EuclideanAnalytification U}
  {C D : EuclideanCompactification U AU}

/-- The full existing Proposition554Goal transports from D to C when the
fixed compact-support structures are MHS-isomorphic and the underlying
isomorphism commutes with the prescribed maps to the same ordinary MHS.
This proves both the weight bounds and the actual-arrow compatibility;
it does not construct the geometric MHS comparison hypothesis. -/
theorem proposition554Goal_of_mhs_iso
    (k : ℕ)
    (HC : MixedStructureOnRelative C.toAlgebraic.boundaryInclusion (k : ℤ))
    (HD : MixedStructureOnRelative D.toAlgebraic.boundaryInclusion (k : ℤ))
    (HU : AbsoluteMixed AU.analytic.space (k : ℤ))
    (e : compactSupportMixedObject (C := C.toAlgebraic) (k := (k : ℤ)) HC ≅
      compactSupportMixedObject (C := D.toAlgebraic) (k := (k : ℤ)) HD)
    (hnatural : (FieldMixedHodgeCat.forget (K := ℚ)).map e.hom ≫
        D.toOrdinary (k : ℤ) = C.toOrdinary (k : ℤ))
    (hD : D.Proposition554Goal k HD HU) :
    C.Proposition554Goal k HC HU := by
  letI := HC.finite
  letI := HD.finite
  letI := HU.finite
  obtain ⟨hweights, d, hd⟩ := hD
  refine ⟨?_, ?_⟩
  · intro m hm
    exact hweights m
      ((relativeWeightOccurs_iff_of_mhs_iso
        (C := C.toAlgebraic) (D := D.toAlgebraic) HC HD e m).mp hm)
  · refine ⟨FieldMixedHodgeMorphism.comp d e.hom, ?_⟩
    change d.linear.comp e.hom.linear = (C.toOrdinary (k : ℤ)).hom
    rw [hd]
    exact congrArg
      (fun q : C.compactBetti (k : ℤ) ⟶
        (singularCochains AU.analytic.space).homology (k : ℤ) => q.hom)
      hnatural

end EuclideanCompactification
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
