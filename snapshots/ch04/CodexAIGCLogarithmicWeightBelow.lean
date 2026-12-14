import CodexAIGCCh04Sec01StatementsBase

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogarithmicWeightBelow

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem ambient_negative (n : ℤ) (hn : n < 0) :
    IsZero ((logarithmicDeRham D).X n) := by
  letI : (logarithmicDeRham D).IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE
      ((logarithmicDeRhamNat D).extend ComplexShape.embeddingUpNat) 0)
  exact (logarithmicDeRham D).isZero_of_isStrictlyGE 0 n hn

/-- Weight exhaustivity makes the original inclusion an isomorphism in
each nonnegative complex degree at or below the specified weight. -/
theorem full_at (n : ℕ) (m : ℤ) (hn : (n : ℤ) ≤ m) :
    IsIso (((logWeight D).step m).arrow.f (n : ℤ)) := by
  let W := logWeight D
  let F := HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) (n : ℤ)
  let P := W.step (n : ℤ)
  let Q := W.step m
  let u := Subobject.ofLE P Q (W.monotone hn)
  have hu : u.f (n : ℤ) ≫ Q.arrow.f (n : ℤ) = P.arrow.f (n : ℤ) :=
    congrArg (fun v => v.f (n : ℤ)) (Subobject.ofLE_arrow (W.monotone hn))
  letI : IsIso (P.arrow.f (n : ℤ)) := CodexLogWeightUpper63.degree_full D n
  letI : Epi (u.f (n : ℤ) ≫ Q.arrow.f (n : ℤ)) :=
    hu.symm ▸ inferInstanceAs (Epi (P.arrow.f (n : ℤ)))
  letI : Epi (Q.arrow.f (n : ℤ)) := epi_of_epi (u.f (n : ℤ)) (Q.arrow.f (n : ℤ))
  letI : Mono (Q.arrow.f (n : ℤ)) := inferInstanceAs (Mono (F.map Q.arrow))
  exact isIso_of_mono_of_epi (Q.arrow.f (n : ℤ))

/-- The original logarithmic weight quotient vanishes in every degree
strictly below its weight. -/
theorem term_zero (m n : ℤ) (hn : n < m) :
    IsZero (((logWeight D).graded m).X n) := by
  let W := logWeight D
  let F := HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) n
  let i := W.gradedInclusion m
  let p := W.gradedProjection m
  letI : Epi p := inferInstanceAs (Epi (cokernel.π i))
  letI : Epi (p.f n) := inferInstanceAs (Epi (F.map p))
  by_cases h0 : n < 0
  · let B := W.step m
    letI : Mono (B.arrow.f n) := inferInstanceAs (Mono (F.map B.arrow))
    exact IsZero.of_epi (p.f n) (IsZero.of_mono (B.arrow.f n) (ambient_negative D n h0))
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hq' : (q : ℤ) ≤ m - 1 := by omega
    let A := W.step (m - 1)
    let B := W.step m
    have hA : IsIso (A.arrow.f n) := hq ▸ full_at D q (m - 1) hq'
    letI : IsIso (A.arrow.f n) := hA
    have hi : i.f n ≫ B.arrow.f n = A.arrow.f n :=
      congrArg (fun v => v.f n) (Subobject.ofLE_arrow (W.monotone (show m-1 ≤ m by omega)))
    letI : IsIso (B.arrow.f n) := hq ▸ full_at D q m (by omega)
    letI : IsIso (i.f n ≫ B.arrow.f n) := hi.symm ▸ inferInstanceAs (IsIso (A.arrow.f n))
    letI : IsIso (i.f n) := IsIso.of_isIso_comp_right (i.f n) (B.arrow.f n)
    have hzero : i.f n ≫ p.f n = 0 :=
      congrArg (fun v => v.f n) (W.gradedInclusion_projection m)
    have hpzero : p.f n = 0 := (cancel_epi (i.f n)).1 (hzero.trans (comp_zero (f := i.f n)).symm)
    apply (IsZero.iff_id_eq_zero _).2
    apply (cancel_epi (p.f n)).1
    simp only [hpzero, zero_comp]

theorem homology_zero (m n : ℤ) (hn : n < m) :
    IsZero (((logWeight D).graded m).homology n) :=
  (((logWeight D).graded m).sc n).isZero_homology_of_isZero_X₂ (term_zero D m n hn)

#print axioms full_at
#print axioms homology_zero

end CodexAIGC.LogarithmicWeightBelow
