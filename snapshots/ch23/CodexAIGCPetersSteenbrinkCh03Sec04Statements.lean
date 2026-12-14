import CodexAIGCMixedConeLongExact
import CodexAIGCNormalizedMixedCone

/-!
# Peters–Steenbrink §3.4 The Mixed Cone (book pp. 76–78)

Theorem 3.22(1–2), normalized rational identity-comparison specialization.
This file reuses the actual mathlib mapping cone, strict W/F filtrations,
the split short exact sequence and the snake-lemma connection. All stated
non-sheaf MHS claims below have existing proofs. We do NOT claim that the
general sheaf comparison zigzags have been converted to cone pseudomorphisms.

The general-sheaf statement-only complements (Theorem 3.22(1–3),
Remark 3.23, Examples 3.24/3.26, Lemma–Definition 3.25) are recorded in
CodexAIGCPetersSteenbrinkCh03Sec04SheafStatements.lean. They carry
explicit proof obligations and conditional geometric Hodge–De Rham inputs.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04
open CodexAIGC.MixedHodge
open CategoryTheory
universe u

variable (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered)

/-- Theorem 3.22(1), the actual normalized mixed cone. -/
def theorem_3_22_1_mixedCone : NormalizedRationalMixedHodgeComplex.{u} :=
  H.mixedCone J f

/-- The book's weight formula W_m Cone^i(f) =
W_{m-1} H^{i+1} ⊕ W_m J^i, expressed in actual cone coordinates. -/
theorem theorem_3_22_1_weight (i m : ℤ) :
    ((FilteredRationalCochainComplex.mixedCone f).weight i).step m =
      (((H.filtered.weight (i+1)).step (m-1)).prod
        ((J.filtered.weight i).step m)).comap
          (FilteredRationalCochainComplex.coneCoordinates f.chainMap i).toLinearMap :=
  rfl

/-- The book's Hodge formula F^p Cone^i(f) =
F^p H^{i+1} ⊕ F^p J^i, expressed in actual complex coordinates. -/
theorem theorem_3_22_1_hodge (i p : ℤ) :
    ((FilteredRationalCochainComplex.mixedCone f).hodge i).step p =
      (((H.filtered.hodge (i+1)).step p).prod
        ((J.filtered.hodge i).step p)).comap
          (FilteredRationalCochainComplex.coneComplexCoordinates f.chainMap i).toLinearMap :=
  rfl

/-- Theorem 3.22(1), the weight-graded cone splits into the shifted
source graded piece and the target graded piece as Hodge complexes. -/
def theorem_3_22_1_grading (m : ℤ) :
    HodgeFilteredRationalCochainComplex.Iso
      ((FilteredRationalCochainComplex.mixedCone f).weightGradedHodgeFiltered m)
      ((H.filtered.weightGradedHodgeFiltered (m-1)).shiftOne.product
        (J.filtered.weightGradedHodgeFiltered m)) :=
  FilteredRationalCochainComplex.mixedConeGradedHodgeIso f m

/-- Theorem 3.22(2), the exact cone sequence
0 → J → Cone(f) → H[1] → 0, with mathlib's actual triangle signs. -/
theorem theorem_3_22_2_shortExact :
    (FilteredRationalCochainComplex.mixedConeShortComplex f).ShortExact :=
  FilteredRationalCochainComplex.mixedConeShortExact f

/-- The inclusion on actual cohomology is an MHS morphism. -/
def theorem_3_22_2_inclusion (n : ℤ) :
    MixedHodgeMorphism (J.cohomologyMixed n)
      ((H.mixedCone J f).cohomologyMixed n) :=
  H.mixedConeCohomologyInclusion J f n

/-- The projection on actual cohomology is an MHS morphism. -/
def theorem_3_22_2_projection (n : ℤ) :
    MixedHodgeMorphism ((H.mixedCone J f).cohomologyMixed n)
      (H.mixedShiftOne.cohomologyMixed n) :=
  H.mixedConeCohomologyProjection J f n

/-- The connecting map, with actual snake-lemma linear part, is an MHS morphism. -/
def theorem_3_22_2_connecting (n : ℤ) :
    MixedHodgeMorphism (H.mixedShiftOne.cohomologyMixed n)
      (J.cohomologyMixed (n+1)) :=
  H.mixedConeCohomologyConnecting J f n

/-- Theorem 3.22(2), exactness at cone cohomology. -/
theorem theorem_3_22_2_exactMiddle (n : ℤ) :
    LinearMap.range (H.mixedConeCohomologyInclusion J f n).linear =
      LinearMap.ker (H.mixedConeCohomologyProjection J f n).linear :=
  H.mixedConeCohomology_exact_middle J f n

/-- Theorem 3.22(2), exactness at shifted source cohomology. -/
theorem theorem_3_22_2_exactRight (n : ℤ) :
    LinearMap.range (H.mixedConeCohomologyProjection J f n).linear =
      LinearMap.ker (H.mixedConeCohomologyConnecting J f n).linear :=
  H.mixedConeCohomology_exact_right J f n

/-- Theorem 3.22(2), exactness at target cohomology in the next degree. -/
theorem theorem_3_22_2_exactLeft (n : ℤ) :
    LinearMap.range (H.mixedConeCohomologyConnecting J f n).linear =
      LinearMap.ker (H.mixedConeCohomologyInclusion J f (n+1)).linear :=
  H.mixedConeCohomology_exact_left J f n

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04
