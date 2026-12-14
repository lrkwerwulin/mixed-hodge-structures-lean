import CodexAIGCExhaustiveFilteredModuleQuasiIso
import CodexAIGCPetersSteenbrinkCh04GeneralFilteredComplexes
import CodexAIGCFilteredColimitStageHomology
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.ExhaustiveSheafFilteredQuasiIso

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.PetersSteenbrink.Ch04 SheafFilteredQuasiIsoDetection

variable (R : Type) [CommRing R] (T : TopCat)

def LowerBounded {C : Complex R T} (W : GeneralWeight C) : Prop :=
  ∀ n : ℤ, ∃ a : ℤ, IsZero ((W.step a : Complex R T).X n)

private theorem stalk_exhaustive {C : Complex R T} (W : GeneralWeight C)
    (he : W.Exhaustive) (x : T) (n : ℤ) (z : ((onComplexes R T x).obj C).X n) :
    ∃ (a : ℤ) (y : ((onComplexes R T x).obj (W.step a : Complex R T)).X n),
      ((onComplexes R T x).map (W.step a).arrow).f n y = z := by
  obtain ⟨hc⟩ := he
  let G := stalk R T x
  let H := onComplexes R T x
  let E := HomologicalComplex.eval (ModuleCat R) (.up ℤ) n
  letI : G.IsLeftAdjoint := instIsLeftAdjointSheafCompPresheafForgetStalkFunctor x
  letI : PreservesColimit W.diagram H :=
    FilteredColimitStageHomology.preservesColimit_onComplexes W.diagram G
  have hs : IsColimit (E.mapCocone (H.mapCocone W.cocone)) :=
    isColimitOfPreserves E (isColimitOfPreserves H hc)
  exact Concrete.isColimit_exists_rep ((W.diagram ⋙ H) ⋙ E) hs z

private def projection {C : Complex R T} (W : GeneralWeight C) (a : ℤ) :
    (W.step a : Complex R T) ⟶ W.graded a := cokernel.π (W.gradedInclusion a)

def layers (x : T) (C : GeneralFilteredComplex R T)
    (hl : LowerBounded R T C.weight) (he : C.weight.Exhaustive) :
    ExhaustiveFilteredModuleQuasiIso.Layers R :=
  let F := stalk R T x
  let H := onComplexes R T x
  letI : H.Additive := onComplexes_additive R T x
  { complex := H.obj C.complex
    layer a := H.obj (C.weight.step a : Complex R T)
    inclusion a := H.map (C.weight.step a).arrow
    mono a := by
      apply HomologicalComplex.mono_of_mono_f
      intro n
      change Mono (F.map ((C.weight.step a).arrow.f n))
      infer_instance
    transition h := H.map (Subobject.ofLE _ _ (C.weight.monotone h))
    transition_inclusion h := by rw [← H.map_comp,Subobject.ofLE_arrow]
    grade a := H.obj (C.weight.graded a)
    projection a := H.map (projection R T C.weight a)
    zero a := by
      change H.map (C.weight.gradedInclusion a) ≫ H.map (cokernel.π _) = 0
      rw [← H.map_comp,cokernel.condition,H.map_zero]
    exact a := by
      let j := C.weight.gradedInclusion a
      let q := projection R T C.weight a
      let S := ShortComplex.mk j q (cokernel.condition j)
      letI : Mono j := by dsimp [j,GeneralWeight.gradedInclusion]; infer_instance
      letI : Mono S.f := inferInstanceAs (Mono j)
      letI : Epi q := inferInstanceAs (Epi (cokernel.π j))
      letI : Epi S.g := inferInstanceAs (Epi q)
      have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel j }
      apply HomologicalComplex.shortExact_of_degreewise_shortExact
      intro n
      let E := S.map (eval (ModuleSheaf R T) (.up ℤ) n)
      have he : E.ShortExact := hs.map (eval (ModuleSheaf R T) (.up ℤ) n)
      letI : Mono E.f := he.mono_f
      letI : Epi E.g := he.epi_g
      exact he.map F
    lower n := by
      obtain ⟨a,ha⟩ := hl n
      exact ⟨a,F.map_isZero ha⟩
    exhaustive n z := stalk_exhaustive R T C.weight he x n z }

def map (x : T) {C D : GeneralFilteredComplex R T}
    (hC : LowerBounded R T C.weight) (hD : LowerBounded R T D.weight)
    (eC : C.weight.Exhaustive) (eD : D.weight.Exhaustive) (g : C ⟶ D) :
    ExhaustiveFilteredModuleQuasiIso.Map
      (layers R T x C hC eC) (layers R T x D hD eD) :=
  let H := onComplexes R T x
  { chainMap := H.map g.chainMap
    layerMap a := H.map (g.weightMap a)
    comm a := by
      change H.map (g.weightMap a) ≫ H.map (D.weight.step a).arrow =
        H.map (C.weight.step a).arrow ≫ H.map g.chainMap
      rw [← H.map_comp,g.comm,H.map_comp]
    gradeMap a := H.map (g.gradedMap a)
    grade_comm a := by
      change H.map (g.weightMap a) ≫ H.map (projection R T D.weight a) =
        H.map (projection R T C.weight a) ≫ H.map (g.gradedMap a)
      rw [← H.map_comp,← H.map_comp]
      apply H.congr_map
      simp [projection,GeneralFilteredMap.gradedMap,cokernel.map] }

/-- Graded comparison for exhaustive increasing filtrations bounded below
in each degree. Exhaustiveness is genuinely a colimit condition, and does
not assert eventual equality with the whole complex in a finite weight. -/
theorem quasiIso_of_graded {C D : GeneralFilteredComplex R T}
    (hC : LowerBounded R T C.weight) (hD : LowerBounded R T D.weight)
    (eC : C.weight.Exhaustive) (eD : D.weight.Exhaustive) (g : C ⟶ D)
    (hg : generalFilteredQuasiIso R T g) : QuasiIso g.chainMap := by
  have hs (x : T) : QuasiIso ((onComplexes R T x).map g.chainMap) := by
    apply ExhaustiveFilteredModuleQuasiIso.quasiIso_of_graded (map R T x hC hD eC eD g)
    intro a
    letI : QuasiIso (g.gradedMap a) := hg a
    exact HomologicalComplex.quasiIso_map_of_preservesHomology (g.gradedMap a) (stalk R T x)
  apply (quasiIso_iff g.chainMap).2
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap g.chainMap n).2
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (homologyMap g.chainMap n)).2
  intro x
  let F := stalk R T x
  let H := onComplexes R T x
  change IsIso (F.map (homologyMap g.chainMap n))
  letI : QuasiIso (H.map g.chainMap) := hs x
  let eC := mappedCohomologyIso F C.complex n
  let eD := mappedCohomologyIso F D.complex n
  have hn : homologyMap (H.map g.chainMap) n ≫ eD.hom =
      eC.hom ≫ F.map (homologyMap g.chainMap n) := mappedCohomologyIso_naturality F g.chainMap n
  have he : F.map (homologyMap g.chainMap n) =
      eC.inv ≫ homologyMap (H.map g.chainMap) n ≫ eD.hom := by
    calc
      _ = eC.inv ≫ (eC.hom ≫ F.map (homologyMap g.chainMap n)) := by simp
      _ = _ := by rw [← hn]
  rw [he]
  infer_instance

end CodexAIGC.ExhaustiveSheafFilteredQuasiIso

#print axioms CodexAIGC.ExhaustiveSheafFilteredQuasiIso.quasiIso_of_graded
