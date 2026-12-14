import CodexAIGCComplexCohomologyFunctor
import CodexAIGCNativeGodementStalkSplitting
import CodexAIGCOpenSectionsComparison
import Mathlib.Algebra.Category.ModuleCat.AB

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex

namespace CodexAIGC.SheafQuasiIsoNeighborhoodBasis

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeGodement

variable {R : Type} [CommRing R] {X : TopCat.{0}}

private abbrev P := TopCat.Presheaf (ModuleCat R) X

private theorem stalk_iso {F G : P (R := R) (X := X)} (f : F ⟶ G) (x : X)
    (h : ∀ V : Opens X, x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧ IsIso (f.app (op U))) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map f) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro s t hst
    obtain ⟨U,hu,s,rfl⟩ := F.exists_germ_eq s
    obtain ⟨V,hv,t,rfl⟩ := F.exists_germ_eq t
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at hst
    obtain ⟨W,hw,iU,iV,heq⟩ := G.germ_eq x hu hv _ _ hst
    obtain ⟨T,ht,hTW,hiso⟩ := h W hw
    let iT : T ⟶ W := homOfLE hTW
    have heqT := congrArg (G.map iT.op) heq
    have hinj := ((ConcreteCategory.isIso_iff_bijective (f.app (op T))).mp hiso).1
    have he : F.map (iT ≫ iU).op s = F.map (iT ≫ iV).op t := by
      apply hinj
      simpa only [Functor.map_comp, op_comp, ConcreteCategory.comp_apply,
        ← f.naturality_apply] using heqT
    have hg := congrArg (F.germ T x ht) he
    simpa only [F.germ_res_apply] using hg
  · intro t
    obtain ⟨V,hv,t,rfl⟩ := G.exists_germ_eq t
    obtain ⟨U,hu,hUV,hiso⟩ := h V hv
    have hsurj := ((ConcreteCategory.isIso_iff_bijective (f.app (op U))).mp hiso).2
    obtain ⟨s,hs⟩ := hsurj (G.map (homOfLE hUV).op t)
    refine ⟨F.germ U x hu s,?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,hs]
    exact G.germ_res_apply (homOfLE hUV) x hu t

private theorem stalk_preservesHomology (x : X) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).PreservesHomology := by
  letI : PreservesFiniteLimits (TopCat.Presheaf.stalkFunctor (ModuleCat R) x) := by
    dsimp only [TopCat.Presheaf.stalkFunctor]
    letI : PreservesLimits
        ((Functor.whiskeringLeft (OpenNhds x)ᵒᵖ (Opens X)ᵒᵖ (ModuleCat R)).obj
          (OpenNhds.inclusion x).op) := inferInstance
    exact comp_preservesFiniteLimits _ _
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

private theorem presheaf_stalk_quasiIso {A B : CochainComplex (P (R := R) (X := X)) ℤ}
    (f : A ⟶ B) (x : X)
    (h : ∀ V : Opens X, x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
      QuasiIso ((((evaluation (Opens X)ᵒᵖ (ModuleCat R)).obj (op U)).mapHomologicalComplex
        (.up ℤ)).map f)) :
    QuasiIso (((TopCat.Presheaf.stalkFunctor (ModuleCat R) x).mapHomologicalComplex (.up ℤ)).map f) := by
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat R) x
  letI : F.PreservesHomology := stalk_preservesHomology x
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hi : IsIso (F.map (homologyMap f n)) := by
    apply stalk_iso (homologyMap f n) x
    intro V hxV
    obtain ⟨U,hxU,hUV,hQI⟩ := h V hxV
    refine ⟨U,hxU,hUV,?_⟩
    let G := (evaluation (Opens X)ᵒᵖ (ModuleCat R)).obj (op U)
    letI : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map f) := hQI
    have hcomp : IsIso ((mappedCohomologyIso G A n).hom ≫ G.map (homologyMap f n)) := by
      rw [← mappedCohomologyIso_naturality G f n]
      infer_instance
    exact (isIso_comp_left_iff (mappedCohomologyIso G A n).hom _).mp hcomp
  have hcomp : IsIso (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f) n ≫
      (mappedCohomologyIso F B n).hom) := by
    rw [mappedCohomologyIso_naturality F f n]
    infer_instance
  exact (isIso_comp_right_iff _ (mappedCohomologyIso F B n).hom).mp hcomp

/-- Section quasi-isomorphisms on a cofinal family of neighborhoods imply
a quasi-isomorphism of the actual sheaf complexes. -/
theorem quasiIso {A B : CochainComplex (ModuleSheaf R X) ℤ} (f : A ⟶ B)
    (h : ∀ (x : X) (V : Opens X), x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
      QuasiIso (((OpenSectionsComparison.eval R U).mapHomologicalComplex (.up ℤ)).map f)) :
    QuasiIso f := by
  let G := TopCat.Sheaf.forget (ModuleCat R) X
  let g := (G.mapHomologicalComplex (.up ℤ)).map f
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (homologyMap f n)).2
  intro x
  let F := godementStalkFunctor R X x
  letI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) := by
    exact presheaf_stalk_quasiIso g x (h x)
  have hcomp : IsIso ((mappedCohomologyIso F A n).hom ≫ F.map (homologyMap f n)) := by
    rw [← mappedCohomologyIso_naturality F f n]
    infer_instance
  exact (isIso_comp_left_iff (mappedCohomologyIso F A n).hom _).mp hcomp

#print axioms quasiIso

end CodexAIGC.SheafQuasiIsoNeighborhoodBasis