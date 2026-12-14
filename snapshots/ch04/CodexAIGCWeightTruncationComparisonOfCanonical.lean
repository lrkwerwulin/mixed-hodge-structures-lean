import CodexAIGCWeightGradedConcentration
import CodexAIGCCanonicalTruncationComparison
import CodexAIGCNativeSheafWeightedGradedFunctor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.WeightTruncationComparisonOfCanonical

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData

variable {R : Type} [CommRing R] {X : TopCat}

/-- Equip the same bounded-below ambient complex with the source filtration. -/
abbrev withWeight (B : BoundedFiltered R X) (W : Increasing R X B.complex) : BoundedFiltered R X where
  complex := B.complex
  boundedBelow := B.boundedBelow
  weight := W

private theorem step_quasiIso (B : BoundedFiltered R X)
    (W : Increasing R X B.complex) (g : WeightedMap (withWeight B W) B)
    (hC : ∀ m, SubcomplexOfDegreeSubobjects.CanonicalCondition B.complex m (W.step m))
    (hg : g.chainMap = 𝟙 B.complex)
    (hG : ∀ q j : ℤ, j ≠ q → IsZero ((B.weight.graded q).homology j))
    (m : ℤ) : QuasiIso (g.weightMap m) := by
  let C := withWeight B W
  let A := C.weight.step m
  let D := B.weight.step m
  let u := g.weightMap m
  have hW := hC m
  apply (quasiIso_iff u).2
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap u n).2
  by_cases hn : n ≤ m
  · letI : IsIso (homologyMap D.arrow n) :=
      WeightGradedConcentration.isIso_ambient B.weight m n hn hG
    have hq : QuasiIsoAt A.arrow n :=
      CanonicalTruncationComparison.canonical_quasiIsoAt B.complex m A hW n hn
    letI : IsIso (homologyMap A.arrow n) :=
      (quasiIsoAt_iff_isIso_homologyMap A.arrow n).1 hq
    have hcomm : u ≫ D.arrow = A.arrow ≫ g.chainMap := g.comm m
    have hidentity : A.arrow ≫ g.chainMap = A.arrow ≫ 𝟙 B.complex :=
      congrArg (fun f : B.complex ⟶ B.complex => A.arrow ≫ f) hg
    have hc : u ≫ D.arrow = A.arrow :=
      hcomm.trans (hidentity.trans (Category.comp_id A.arrow))
    have h : homologyMap u n ≫ homologyMap D.arrow n = homologyMap A.arrow n :=
      (homologyMap_comp u D.arrow n).symm.trans (congrArg (fun f => homologyMap f n) hc)
    letI : IsIso (homologyMap u n ≫ homologyMap D.arrow n) :=
      h.symm ▸ inferInstanceAs (IsIso (homologyMap A.arrow n))
    exact IsIso.of_isIso_comp_right (homologyMap u n) (homologyMap D.arrow n)
  · have hm : m < n := lt_of_not_ge hn
    have hA := CanonicalTruncationComparison.canonical_high_homology_zero B.complex m A hW n hm
    have hB := WeightGradedConcentration.step_homology_zero B.weight m n hm hG
    exact hA.isIso hB (homologyMap u n)

/-- A filtration on the same complex with diagonal cohomology of its
successive grades receives a filtered quasi-isomorphism from the original
canonical truncation, carried by the identity of the ambient complex. -/
theorem filteredQuasiIso (B : BoundedFiltered R X)
    (W : Increasing R X B.complex) (g : WeightedMap (withWeight B W) B)
    (hC : ∀ m, SubcomplexOfDegreeSubobjects.CanonicalCondition B.complex m (W.step m))
    (hg : g.chainMap = 𝟙 B.complex)
    (hG : ∀ q j : ℤ, j ≠ q → IsZero ((B.weight.graded q).homology j)) :
    FilteredQuasiIso R X g := by
  intro a
  let C := withWeight B W
  let S := WeightGradedConcentration.sequence C.weight a
  let T := WeightGradedConcentration.sequence B.weight a
  let l := g.weightMap (a-1)
  let r := g.weightMap a
  let s := g.gradedMap a
  have h₁ : l ≫ T.f = S.f ≫ r := by
    let i := (B.weight.step a).arrow
    have tl : T.f ≫ i = (B.weight.step (a-1)).arrow :=
      Subobject.ofLE_arrow (B.weight.monotone (show a-1 ≤ a by omega))
    have sl : S.f ≫ (C.weight.step a).arrow = (C.weight.step (a-1)).arrow :=
      Subobject.ofLE_arrow (C.weight.monotone (show a-1 ≤ a by omega))
    apply (cancel_mono i).1
    calc
      _ = l ≫ (B.weight.step (a-1)).arrow := by rw [Category.assoc, tl]
      _ = (C.weight.step (a-1)).arrow ≫ g.chainMap := g.comm (a-1)
      _ = S.f ≫ (C.weight.step a).arrow ≫ g.chainMap := by rw [← Category.assoc, sl]
      _ = _ := by rw [Category.assoc, g.comm a]
  have h₂ : r ≫ T.g = S.g ≫ s := by
    change g.weightMap a ≫ B.weight.gradedProjection a =
      C.weight.gradedProjection a ≫ g.gradedMap a
    simp only [Increasing.gradedProjection, WeightedMap.gradedMap, cokernel.map]
    exact (cokernel.π_desc _ _ _).symm
  let f : S ⟶ T := ⟨l, r, s, h₁, h₂⟩
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ f
    (WeightGradedConcentration.shortExact C.weight a)
    (WeightGradedConcentration.shortExact B.weight a)
    (step_quasiIso B W g hC hg hG (a-1)) (step_quasiIso B W g hC hg hG a)

#print axioms filteredQuasiIso

end CodexAIGC.WeightTruncationComparisonOfCanonical
