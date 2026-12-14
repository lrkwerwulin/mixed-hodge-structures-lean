import CodexAIGCFilteredModuleQuasiIso
import CodexAIGCNativeSheafWeightedGradedFunctor
import CodexAIGCComplexCohomologyFunctor
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.SheafFilteredQuasiIsoDetection
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
variable (R : Type) [CommRing R] (T : TopCat)

def stalk (x : T) : ModuleSheaf R T ⥤ ModuleCat.{0} R :=
  TopCat.Sheaf.forget (ModuleCat.{0} R) T ⋙
    TopCat.Presheaf.stalkFunctor (X := T) (ModuleCat.{0} R) x

instance stalk_additive (x : T) : (stalk R T x).Additive where
  map_add := by
    intro A B f g
    letI : (TopCat.Presheaf.stalkFunctor (X := T) (ModuleCat.{0} R) x).Additive :=
      TopCat.instAdditivePresheafStalkFunctor x
    exact Functor.map_add (TopCat.Presheaf.stalkFunctor (X := T) (ModuleCat.{0} R) x)
instance stalk_preservesFiniteLimits (x : T) : PreservesFiniteLimits (stalk R T x) := by
  exact TopCat.Sheaf.instPreservesFiniteLimitsCompPresheafForgetStalkFunctor x
instance stalk_preservesFiniteColimits (x : T) : PreservesFiniteColimits (stalk R T x) := by
  letI : (stalk R T x).IsLeftAdjoint := instIsLeftAdjointSheafCompPresheafForgetStalkFunctor x
  infer_instance
instance stalk_preservesHomology (x : T) : (stalk R T x).PreservesHomology :=
  Functor.preservesHomologyOfExact _

def onComplexes (x : T) := (stalk R T x).mapHomologicalComplex (.up ℤ)

instance onComplexes_additive (x : T) : (onComplexes R T x).Additive :=
  Functor.map_homogical_complex_additive _ _

def layers (x : T) (C : BoundedFiltered R T) : FilteredModuleQuasiIso.Layers R :=
  let F := stalk R T x
  let H := onComplexes R T x
  letI : PreservesFiniteLimits F := stalk_preservesFiniteLimits R T x
  letI : PreservesFiniteColimits F := stalk_preservesFiniteColimits R T x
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
    projection a := H.map (C.weight.gradedProjection a)
    zero a := by
      change H.map (C.weight.gradedInclusion a) ≫ H.map (C.weight.gradedProjection a) = 0
      rw [← H.map_comp,Increasing.gradedInclusion_projection,H.map_zero]
    exact a := by
      let j := C.weight.gradedInclusion a
      let q := C.weight.gradedProjection a
      let S := ShortComplex.mk j q (Increasing.gradedInclusion_projection C.weight a)
      letI : Mono j := by dsimp [j,Increasing.gradedInclusion]; infer_instance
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
      obtain ⟨a,ha⟩ := C.weight.degree_lower n
      exact ⟨a,F.map_isZero ha⟩
    upper n := by
      obtain ⟨a,ha⟩ := C.weight.degree_upper n
      letI := ha
      refine ⟨a,?_⟩
      change IsIso (F.map ((C.weight.step a).arrow.f n))
      infer_instance }

def map (x : T) {C D : BoundedFiltered R T} (g : C ⟶ D) :
    FilteredModuleQuasiIso.Map (layers R T x C) (layers R T x D) :=
  let H := onComplexes R T x
  { chainMap := H.map g.chainMap
    layerMap a := H.map (g.weightMap a)
    comm a := by
      change H.map (g.weightMap a) ≫ H.map (D.weight.step a).arrow =
        H.map (C.weight.step a).arrow ≫ H.map g.chainMap
      rw [← H.map_comp,g.comm,H.map_comp]
    gradeMap a := H.map (g.gradedMap a)
    grade_comm a := by
      change H.map (g.weightMap a) ≫ H.map (D.weight.gradedProjection a) =
        H.map (C.weight.gradedProjection a) ≫ H.map (g.gradedMap a)
      rw [← H.map_comp,← H.map_comp]
      apply H.congr_map
      simp [Increasing.gradedProjection,WeightedMap.gradedMap,cokernel.map] }

theorem quasiIso_of_graded {C D : BoundedFiltered R T} (g : C ⟶ D)
    (hg : FilteredQuasiIso R T g) : QuasiIso g.chainMap := by
  have hs (x : T) : QuasiIso ((onComplexes R T x).map g.chainMap) := by
    apply FilteredModuleQuasiIso.quasiIso_of_graded (map R T x g)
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

end CodexAIGC.SheafFilteredQuasiIsoDetection
