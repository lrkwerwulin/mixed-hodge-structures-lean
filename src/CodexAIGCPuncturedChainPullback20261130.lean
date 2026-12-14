import CodexAIGCPuncturedChainPullbackCore20261130
import CodexAIGCPuncturedPullbackExistence20261130

/-!
# Pullback of the actual punctured complex and its logarithmic square

The section construction is lifted through sheafification and the
existing zero extension from natural to integer degrees.  The resulting
map has source and target equal to the actual `puncturedPlus` objects.
The logarithmic square is proved using section generators and the
coordinate normalization of the existing logarithmic pullback.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients
namespace PuncturedPullback

/-- The specified logarithmic chain map expressed in its original
nonnegative-degree sheaf terms. -/
def logarithmicSheafMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ) :
    logarithmicFormSheaf C.divisor.analytic p ⟶
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).obj
        (logarithmicFormSheaf E.divisor.analytic p) :=
  (logarithmicTermIso C.divisor.analytic p).inv ≫ (logPullbackMap P).f p ≫
    (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
      (logarithmicTermIso E.divisor.analytic p).hom

theorem logarithmicSheafMap_apply {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (a : LogarithmicForm C.divisor.analytic O p) :
    (((logarithmicSheafMap P p).hom.app (op O)).hom)
      (((logSectionUnit C.divisor.analytic p).app (op O)).hom a) =
    (((logSectionUnit E.divisor.analytic p).app
      (op (Opens.comap P.map.hom O))).hom (logPullbackSections P O p a)) :=
  (Classical.choose_spec (exists_logPullbackMap P)).1 p O a

/-- The actual logarithmic-inclusion square at sheaf level. -/
theorem sheafMap_logInclusion {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ) :
    logarithmicSheafMap P p ≫ (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
      (logInclusionSheaf E.divisor.analytic p) =
      logInclusionSheaf C.divisor.analytic p ≫ sheafMap P p := by
  apply sheafification_hom_ext C.ambient.analytic.space
    (logFormPresheaf C.divisor.analytic p)
  intro O a
  change (((logInclusionSheaf E.divisor.analytic p).hom.app
      (op (Opens.comap P.map.hom O))).hom)
      ((((logarithmicSheafMap P p).hom.app (op O)).hom)
        (((logSectionUnit C.divisor.analytic p).app (op O)).hom a)) =
    (((sheafMap P p).hom.app (op O)).hom)
      ((((logInclusionSheaf C.divisor.analytic p).hom.app (op O)).hom)
        (((logSectionUnit C.divisor.analytic p).app (op O)).hom a))
  rw [logarithmicSheafMap_apply P O p a,
    logInclusion_unit_apply E.divisor.analytic (Opens.comap P.map.hom O) p
      (logPullbackSections P O p a),
    logInclusion_unit_apply C.divisor.analytic O p a,
    sheafMap_apply P O p a.val, sectionMap_logarithmic_inclusion P O p a]

theorem integerMap_logInclusion_component {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ) :
    (logPullbackMap P).f (p : ℤ) ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
        ((logInclusion E.divisor.analytic).f (p : ℤ)) =
      (logInclusion C.divisor.analytic).f (p : ℤ) ≫ (integerMap P).f (p : ℤ) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map
  apply (cancel_epi (logarithmicTermIso C.divisor.analytic p).inv).1
  apply (cancel_mono (F.map (termIso E.divisor.analytic p).hom)).1
  simp only [Category.assoc]
  rw [← F.map_comp, logInclusion_component E.divisor.analytic p, F.map_comp]
  rw [integerMap_component P p]
  rw [← Category.assoc ((logInclusion C.divisor.analytic).f (p : ℤ))
    (termIso C.divisor.analytic p).hom (sheafMap P p),
    logInclusion_component C.divisor.analytic p]
  simpa only [logarithmicSheafMap, Category.assoc, Iso.inv_hom_id_assoc] using
    sheafMap_logInclusion P p

/-- Strict naturality of the actual logarithmic-to-punctured inclusion
as an equality of integer complex maps. -/
theorem integerMap_logInclusion {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :
    logPullbackMap P ≫ directImageComplexMap ℂ P.map (logInclusion E.divisor.analytic) =
      logInclusion C.divisor.analytic ≫ integerMap P := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | ofNat p =>
    change (logPullbackMap P).f (p : ℤ) ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
        ((logInclusion E.divisor.analytic).f (p : ℤ)) =
      (logInclusion C.divisor.analytic).f (p : ℤ) ≫ (integerMap P).f (p : ℤ)
    exact integerMap_logInclusion_component P p
  | negSucc n =>
    have hzero : IsZero ((logarithmicDeRham C.divisor.analytic).X (Int.negSucc n)) :=
      (logarithmicDeRhamNat C.divisor.analytic).isZero_extend_X
        ComplexShape.embeddingUpNat (Int.negSucc n) (fun p hp => by
          change (p : ℤ) = Int.negSucc n at hp
          omega)
    exact hzero.eq_of_src _ _

/-- The same strict square on the actual bounded-below objects. -/
theorem plusMap_logToPunctured {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :
    (⟨logPullbackMap P⟩ : logarithmicPlus C.divisor.analytic ⟶
        directImagePlus ℂ P.map (logarithmicPlus E.divisor.analytic)) ≫
      (⟨directImageComplexMap ℂ P.map (logInclusion E.divisor.analytic)⟩ :
        directImagePlus ℂ P.map (logarithmicPlus E.divisor.analytic) ⟶
          directImagePlus ℂ P.map (puncturedPlus E.divisor.analytic)) =
      logToPunctured C.divisor.analytic ≫ plusMap P := by
  apply ObjectProperty.hom_ext
  exact integerMap_logInclusion P

end PuncturedPullback
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
