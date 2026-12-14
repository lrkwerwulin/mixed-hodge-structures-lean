import CodexAIGCLogPullbackCoherence20261130

/-!
# Chain-level coherence of the specified logarithmic pullback

Candidate continuation, 2026-11-30. This file has not yet been compiled.
It uses the section-level identity and composition proved in the companion
candidate and the pre-existing uniqueness normalization of logPullbackMap.
No new admitted proof or independently chosen coface family is introduced.

Source: Peters--Steenbrink, Lemma 4.12 (printed p.99), together with the
actual logarithmic-complex maps in Proposition-Definition 4.11 (p.98).
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

namespace LogPullbackCoherence

/-- A chain map in logarithmic degree p, expressed between the original
sheafified section spaces. This is exactly the normalization used by the
pre-existing exists_logPullbackMap, with no added morphism choices. -/
def normalizedMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ)
    (u : logarithmicDeRham C.divisor.analytic ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor.analytic)) :
    logarithmicFormSheaf C.divisor.analytic p ⟶
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).obj
        (logarithmicFormSheaf E.divisor.analytic p) :=
  (logarithmicTermIso C.divisor.analytic p).inv ≫ u.f p ≫
    (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
      (logarithmicTermIso E.divisor.analytic p).hom

/-- The specified logarithmic chain map sends every original section
generator to the sheafification of its specified derivative pullback. -/
theorem normalizedMap_apply {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (a : LogarithmicForm C.divisor.analytic O p) :
    (((normalizedMap P p (logPullbackMap P)).hom.app (op O)).hom)
      (((logSectionUnit C.divisor.analytic p).app (op O)).hom a) =
    (((logSectionUnit E.divisor.analytic p).app
      (op (Opens.comap P.map.hom O))).hom (logPullbackSections P O p a)) :=
  (Classical.choose_spec (exists_logPullbackMap P)).1 p O a

theorem normalizedMap_identity {U : SmoothVariety}
    (C : GoodCompactification U) (p : ℕ) :
    normalizedMap (CompactLogPairMap.identity C) p
      (CodexAIGC.DirectImageIdentity.complexIso ℂ C.ambient.analytic.space
        (logarithmicDeRham C.divisor.analytic)).inv = 𝟙 _ := by
  change (logarithmicTermIso C.divisor.analytic p).inv ≫ 𝟙 _ ≫
    (logarithmicTermIso C.divisor.analytic p).hom = 𝟙 _
  simp only [Category.id_comp, Iso.inv_hom_id]

/-- The original logarithmic pullback of the identity is the actual
identity direct-image comparison. This is proved by the original
section-generator normalization, not by an equality after augmentation. -/
theorem chain_identity {U : SmoothVariety} (C : GoodCompactification U) :
    logPullbackMap (CompactLogPairMap.identity C) =
      (CodexAIGC.DirectImageIdentity.complexIso ℂ C.ambient.analytic.space
        (logarithmicDeRham C.divisor.analytic)).inv := by
  apply Eq.symm
  apply (Classical.choose_spec
    (exists_logPullbackMap (CompactLogPairMap.identity C))).2
  intro p O a
  change (((normalizedMap (CompactLogPairMap.identity C) p
    (CodexAIGC.DirectImageIdentity.complexIso ℂ C.ambient.analytic.space
      (logarithmicDeRham C.divisor.analytic)).inv).hom.app (op O)).hom)
    (((logSectionUnit C.divisor.analytic p).app (op O)).hom a) = _
  rw [normalizedMap_identity, sections_identity] <;> rfl

/-- Normalized degree-p components of an actual composite chain map are
the composites of the normalized components. The inserted intermediate
term isomorphisms cancel, and ordinary direct image is used functorially. -/
theorem normalizedMap_compose {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K) (p : ℕ)
    (u : logarithmicDeRham C.divisor.analytic ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor.analytic))
    (v : logarithmicDeRham E.divisor.analytic ⟶
      directImageComplex ℂ Q.map (logarithmicDeRham K.divisor.analytic)) :
    normalizedMap (CompactLogPairMap.compose P Q) p
      (u ≫ directImageComplexMap ℂ P.map v ≫
        (CodexAIGC.DirectImageComposition.complexIso ℂ Q.map P.map
          (logarithmicDeRham K.divisor.analytic)).hom) =
      normalizedMap P p u ≫
        (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
          (normalizedMap Q p v) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map
  let H := TopCat.Sheaf.pushforward (ModuleCat ℂ) Q.map
  calc
    normalizedMap (CompactLogPairMap.compose P Q) p
        (u ≫ directImageComplexMap ℂ P.map v ≫
          (CodexAIGC.DirectImageComposition.complexIso ℂ Q.map P.map
            (logarithmicDeRham K.divisor.analytic)).hom) =
        (logarithmicTermIso C.divisor.analytic p).inv ≫ u.f p ≫
          F.map (v.f p ≫ H.map (logarithmicTermIso K.divisor.analytic p).hom) := by
      simp only [normalizedMap, HomologicalComplex.comp_f,
        CodexAIGC.DirectImageComposition.complexIso_hom_f,
        Category.comp_id, Functor.map_comp, Category.assoc] <;> rfl
    _ = (logarithmicTermIso C.divisor.analytic p).inv ≫ u.f p ≫
        F.map ((logarithmicTermIso E.divisor.analytic p).hom ≫
          (logarithmicTermIso E.divisor.analytic p).inv ≫ v.f p ≫
            H.map (logarithmicTermIso K.divisor.analytic p).hom) := by
      simp only [Iso.hom_inv_id_assoc]
    _ = normalizedMap P p u ≫ F.map (normalizedMap Q p v) := by
      simp only [normalizedMap, Functor.map_comp, Category.assoc] <;> rfl

/-- Strict composition for the original logarithmic chain maps. Its
orientation is the contravariant pullback orientation of compact log pairs. -/
theorem chain_compose {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K) :
    logPullbackMap (CompactLogPairMap.compose P Q) =
      logPullbackMap P ≫ directImageComplexMap ℂ P.map (logPullbackMap Q) ≫
        (CodexAIGC.DirectImageComposition.complexIso ℂ Q.map P.map
          (logarithmicDeRham K.divisor.analytic)).hom := by
  apply Eq.symm
  apply (Classical.choose_spec
    (exists_logPullbackMap (CompactLogPairMap.compose P Q))).2
  intro p O a
  change (((normalizedMap (CompactLogPairMap.compose P Q) p
    (logPullbackMap P ≫ directImageComplexMap ℂ P.map (logPullbackMap Q) ≫
      (CodexAIGC.DirectImageComposition.complexIso ℂ Q.map P.map
        (logarithmicDeRham K.divisor.analytic)).hom)).hom.app (op O)).hom)
    (((logSectionUnit C.divisor.analytic p).app (op O)).hom a) = _
  rw [normalizedMap_compose]
  change (((normalizedMap Q p (logPullbackMap Q)).hom.app
      (op (Opens.comap P.map.hom O))).hom)
      ((((normalizedMap P p (logPullbackMap P)).hom.app (op O)).hom)
        (((logSectionUnit C.divisor.analytic p).app (op O)).hom a)) = _
  rw [normalizedMap_apply P O p a,
    normalizedMap_apply Q (Opens.comap P.map.hom O) p (logPullbackSections P O p a),
    sections_compose P Q O p] <;> rfl

/-- Changing only proof fields of a compact logarithmic-pair map does
not change the prescribed pullback; the target is transported along the
actual equality of ambient maps. -/
theorem chain_congr_map {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P Q : CompactLogPairMap C E) (h : P.map = Q.map) :
    logPullbackMap P ≫
      eqToHom (congrArg
        (fun f => directImageComplex ℂ f (logarithmicDeRham E.divisor.analytic)) h) =
      logPullbackMap Q := by
  have hP : P = Q := CompactLogPairMap.ext_map P Q h
  cases hP
  simp only [eqToHom_refl, Category.comp_id]

end LogPullbackCoherence
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
