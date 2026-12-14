import CodexAIGCPetersSteenbrinkCh04CanonicalDirectImage

/-! Naturality of cohomology evaluated on an open set, and normalization
of the local derived direct image at the actual sheafification unit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.EvaluationHomologyNaturality

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] (T : TopCat) (U : Opens T)

private abbrev V := evaluationSheafFunctor R T U
private abbrev K := (V R T U).mapHomologicalComplex (.up ℤ)

theorem cycles {A B : Complex R T} (f : A ⟶ B) (n : ℤ) :
    cyclesMap ((K R T U).map f) n ≫ (evaluationCyclesIso R T U B n).hom =
      (evaluationCyclesIso R T U A n).hom ≫ (V R T U).map (cyclesMap f n) := by
  let F := V R T U
  letI : PreservesLimits F := by dsimp [F, V, evaluationSheafFunctor]; infer_instance
  have hA := (Classical.choose_spec (exists_evaluationCyclesIso R T U A n)).1
  have hB := (Classical.choose_spec (exists_evaluationCyclesIso R T U B n)).1
  change (evaluationCyclesIso R T U A n).hom ≫ F.map (A.iCycles n) =
    ((K R T U).obj A).iCycles n at hA
  change (evaluationCyclesIso R T U B n).hom ≫ F.map (B.iCycles n) =
    ((K R T U).obj B).iCycles n at hB
  apply (cancel_mono (F.map (B.iCycles n))).mp
  rw [Category.assoc, hB, cyclesMap_i, Category.assoc, ← F.map_comp,
    cyclesMap_i, F.map_comp, ← Category.assoc, hA]
  rfl

theorem homology {A B : Complex R T} (f : A ⟶ B) (n : ℤ) :
    homologyMap ((K R T U).map f) n ≫ evaluationHomologyComparison R T U B n =
      evaluationHomologyComparison R T U A n ≫ (V R T U).map (homologyMap f n) := by
  let F := V R T U
  let A' := (K R T U).obj A
  let B' := (K R T U).obj B
  let f' := (K R T U).map f
  let eA := (evaluationCyclesIso R T U A n).hom
  let eB := (evaluationCyclesIso R T U B n).hom
  let tA := evaluationHomologyComparison R T U A n
  let tB := evaluationHomologyComparison R T U B n
  have hA : A'.homologyπ n ≫ tA = eA ≫ F.map (A.homologyπ n) :=
    (Classical.choose_spec (exists_evaluationHomologyComparison R T U A n)).1
  have hB : B'.homologyπ n ≫ tB = eB ≫ F.map (B.homologyπ n) :=
    (Classical.choose_spec (exists_evaluationHomologyComparison R T U B n)).1
  change homologyMap f' n ≫ tB = tA ≫ F.map (homologyMap f n)
  apply (cancel_epi (A'.homologyπ n)).mp
  rw [← Category.assoc, homologyπ_naturality, Category.assoc, hB,
    ← Category.assoc, cycles R T U f n, Category.assoc, ← F.map_comp,
    ← homologyπ_naturality, F.map_comp, ← Category.assoc, ← hA, Category.assoc]

theorem isIso_of_previous_term_zero (C : Complex R T) (n : ℤ)
    (h : IsZero (C.X (n-1))) : IsIso (evaluationHomologyComparison R T U C n) := by
  let F := V R T U
  let A := (K R T U).obj C
  have hA : IsZero (A.X (n-1)) := F.map_isZero h
  letI : IsIso (C.homologyπ n) :=
    C.isIso_homologyπ (n-1) n (by simp) (h.eq_of_src _ _)
  letI : IsIso (A.homologyπ n) :=
    A.isIso_homologyπ (n-1) n (by simp) (hA.eq_of_src _ _)
  have hq := (Classical.choose_spec (exists_evaluationHomologyComparison R T U C n)).1
  haveI : IsIso (A.homologyπ n ≫ evaluationHomologyComparison R T U C n) :=
    hq ▸ inferInstanceAs (IsIso ((evaluationCyclesIso R T U C n).hom ≫ F.map (C.homologyπ n)))
  exact IsIso.of_isIso_comp_left (A.homologyπ n) _

theorem directImage_unit {S : TopCat} (f : S ⟶ T) (n : ℤ) :
    (localDirectImageCohomologyUnit R f n).app (op U) ≫
      (canonicalDirectImageCohomologyIso R f n).hom.hom.app (op U) =
    (localDirectImageInjectiveIso R f U n).hom ≫
      evaluationHomologyComparison R T U (derivedDirectImagePlus R f (constantPlus R S)).obj n := by
  let adj := sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)
  let P := localDirectImageCohomologyPresheaf R f n
  let Q := (derivedDirectImagePlus R f (constantPlus R S)).obj.homology n
  let g := canonicalDirectImageCohomologyPresheafMap R f n
  have h := (adj.homEquiv P Q).apply_symm_apply g
  rw [Adjunction.homEquiv_unit] at h
  exact NatTrans.congr_app h (op U)

end CodexAIGC.EvaluationHomologyNaturality

#print axioms CodexAIGC.EvaluationHomologyNaturality.homology
#print axioms CodexAIGC.EvaluationHomologyNaturality.isIso_of_previous_term_zero
#print axioms CodexAIGC.EvaluationHomologyNaturality.directImage_unit
