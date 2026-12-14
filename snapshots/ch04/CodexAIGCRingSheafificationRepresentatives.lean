import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Sites.Abelian

/-! Canonical module-valued sheafification representatives and its locally-zero kernel.
All coefficient and space types are in the actual shared universe zero.
The full sheafification and stalk-unit facts are inferred from the existing native
module-sheaf foundation; no representability or desired global surjectivity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology
open CategoryTheory TopologicalSpace Opposite Filter
namespace CodexAIGC.MixedHodge.RingSheafification
section
variable {R : Type} [CommRing R]
variable {M : Type} [TopologicalSpace M]

lemma ringSheafificationUnit_locallySurjective
    (F : TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) :
    TopCat.Presheaf.IsLocallySurjective
      (toSheafify (Opens.grothendieckTopology (TopCat.of M)) F) := by
  apply (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr
  intro x
  letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
    (X := TopCat.of M) x (ModuleCat.{0} R) F
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

lemma ringSheafificationSection_localRepresentative
    (F : TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) (U : Opens M)
    (s : (sheafify (Opens.grothendieckTopology (TopCat.of M)) F).obj (op U))
    (x : M) (hx : x ∈ U) :
    ∃ (V : Opens M) (hVU : V ≤ U), x ∈ V ∧
      ∃ t : F.obj (op V),
        ((toSheafify (Opens.grothendieckTopology (TopCat.of M)) F).app (op V)) t =
          (sheafify (Opens.grothendieckTopology (TopCat.of M)) F).map
            (homOfLE hVU).op s := by
  obtain ⟨V, hVU, ht, hxV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff _).mp
      (ringSheafificationUnit_locallySurjective F) U s x hx
  exact ⟨V, hVU, hxV, ht⟩

end

section
variable {R : Type} [CommRing R]
variable {M : Type} [TopologicalSpace M]

lemma ringSheafificationUnit_zero_iff_local_restrictions
    (F : TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) (U : Opens M)
    (s : F.obj (op U)) :
    ((toSheafify (Opens.grothendieckTopology (TopCat.of M)) F).app (op U)) s = 0 ↔
      ∀ x : M, x ∈ U → ∃ (V : Opens M) (hVU : V ≤ U),
        x ∈ V ∧ F.map (homOfLE hVU).op s = 0 := by
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) F
  let G : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of M) :=
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat.{0} R)).obj F
  constructor
  · intro hs x hx
    letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
      (X := TopCat.of M) x (ModuleCat.{0} R) F
    have hinj := (ModuleCat.mono_iff_injective
      ((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat.{0} R) x).map η)).mp
        inferInstance
    have hg : F.germ U x hx s = F.germ U x hx 0 := by
      apply hinj
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
        TopCat.Presheaf.stalkFunctor_map_germ_apply,hs,map_zero]
      simp only [map_zero]
    obtain ⟨V,hxV,iVU,iVU',he⟩ := F.germ_eq x hx hx s 0 hg
    refine ⟨V,leOfHom iVU,hxV,?_⟩
    have hi : iVU = homOfLE (leOfHom iVU) := Subsingleton.elim _ _
    rw [←hi]
    simpa only [map_zero] using he
  · intro hs
    apply TopCat.Presheaf.section_ext G
    intro x hx
    obtain ⟨V,hVU,hxV,hv⟩ := hs x hx
    have he := ConcreteCategory.congr_hom (η.naturality (homOfLE hVU).op) s
    change (η.app (op V)) (F.map (homOfLE hVU).op s) =
      G.presheaf.map (homOfLE hVU).op ((η.app (op U)) s) at he
    rw [hv,map_zero] at he
    calc
      G.presheaf.germ U x hx ((η.app (op U)) s) =
          G.presheaf.germ V x hxV
            (G.presheaf.map (homOfLE hVU).op ((η.app (op U)) s)) :=
        (G.presheaf.germ_res_apply (homOfLE hVU) x hxV _).symm
      _ = G.presheaf.germ V x hxV 0 := congrArg (G.presheaf.germ V x hxV) he.symm
      _ = G.presheaf.germ U x hx 0 := by rw [map_zero,map_zero]

end

section
variable {R : Type} [CommRing R]
variable {M J : Type} [TopologicalSpace M] [Finite J]

lemma ringPresheaf_finite_germ_comparison
    (F : TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M))
    (x : M) (U : J → Opens M) (hxU : ∀ j, x ∈ U j)
    (V : Opens M) (hxV : x ∈ V)
    (s : ∀ j, F.obj (op (U j))) (t : F.obj (op V))
    (hg : ∀ j, F.germ (U j) x (hxU j) (s j) = F.germ V x hxV t) :
    ∃ (W : Opens M) (_hxW : x ∈ W) (hWV : W ≤ V)
      (hWU : ∀ j, W ≤ U j),
      ∀ j, F.map (homOfLE (hWU j)).op (s j) =
        F.map (homOfLE hWV).op t := by
  classical
  choose A hxA aU aV he using fun j => F.germ_eq x (hxU j) hxV (s j) t (hg j)
  have hall : ∀ᶠ y in 𝓝 x, ∀ j, y ∈ A j :=
    Filter.eventually_all.mpr fun j => (A j).isOpen.mem_nhds (hxA j)
  have hn : {y | y ∈ V ∧ ∀ j, y ∈ A j} ∈ 𝓝 x :=
    Filter.inter_mem ((V.isOpen.mem_nhds hxV)) hall
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.mp hn
  let W : Opens M := ⟨O, hOo⟩
  have hWV : W ≤ V := fun y hy => (hO hy).1
  have hWA : ∀ j, W ≤ A j := fun j y hy => (hO hy).2 j
  have hWU : ∀ j, W ≤ U j := fun j => (hWA j).trans (leOfHom (aU j))
  refine ⟨W, hxO, hWV, hWU, fun j => ?_⟩
  have h := congrArg (fun z => F.map (homOfLE (hWA j)).op z) (he j)
  change ((F.map (aU j).op ≫ F.map (homOfLE (hWA j)).op).hom) (s j) =
    ((F.map (aV j).op ≫ F.map (homOfLE (hWA j)).op).hom) t at h
  rw [← F.map_comp, ← F.map_comp] at h
  have hu : (aU j).op ≫ (homOfLE (hWA j)).op = (homOfLE (hWU j)).op := Subsingleton.elim _ _
  have hv : (aV j).op ≫ (homOfLE (hWA j)).op = (homOfLE hWV).op := Subsingleton.elim _ _
  rw [hu, hv] at h
  exact h

end

section
variable {R : Type} [CommRing R]
variable {M : Type} [TopologicalSpace M]

lemma ringSheafification_representative_germs
    (F : TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) (T U V : Opens M)
    (hUT : U ≤ T) (hVT : V ≤ T) (x : M) (hxU : x ∈ U) (hxV : x ∈ V)
    (s : (sheafify (Opens.grothendieckTopology (TopCat.of M)) F).obj (op T))
    (u : F.obj (op U)) (v : F.obj (op V))
    (hu : (toSheafify _ F).app (op U) u =
      (sheafify _ F).map (homOfLE hUT).op s)
    (hv : (toSheafify _ F).app (op V) v =
      (sheafify _ F).map (homOfLE hVT).op s) :
    F.germ U x hxU u = F.germ V x hxV v := by
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) F
  letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
    (X := TopCat.of M) x (ModuleCat.{0} R) F
  apply (ModuleCat.mono_iff_injective
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map η)).mp inferInstance
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply, hu, hv,
    TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]

end

end CodexAIGC.MixedHodge.RingSheafification

namespace CodexAIGC.MixedHodge.RingSheafificationCochains
section
variable {R : Type} [CommRing R]
variable {M : Type} [TopologicalSpace M]

def sectionsComplex
    (C : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ)
    (U : Opens M) : CochainComplex (ModuleCat.{0} R) ℕ :=
  (((evaluation (Opens M)ᵒᵖ (ModuleCat.{0} R)).obj (op U)).mapHomologicalComplex
    (.up ℕ)).obj C

def sheafifiedSectionsComplex
    (C : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ)
    (U : Opens M) : CochainComplex (ModuleCat.{0} R) ℕ :=
  sectionsComplex
    (((sheafification (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} R)).mapHomologicalComplex (.up ℕ)).obj C) U

def unitSectionsMap
    (C : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ)
    (U : Opens M) : sectionsComplex C U ⟶ sheafifiedSectionsComplex C U :=
  (((evaluation (Opens M)ᵒᵖ (ModuleCat.{0} R)).obj (op U)).mapHomologicalComplex
    (.up ℕ)).map
      ((NatTrans.mapHomologicalComplex
        (sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of M))
          (ModuleCat.{0} R)).unit (.up ℕ)).app C)

lemma unitSectionsMap_f
    (C : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ)
    (U : Opens M) (n : ℕ) :
    (unitSectionsMap C U).f n =
      (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n)).app (op U) := rfl

lemma unitSectionsMap_zero_iff_local_restrictions
    (C : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ)
    (U : Opens M) (n : ℕ) (s : C.X n |>.obj (op U)) :
    ((unitSectionsMap C U).f n) s = 0 ↔
      ∀ x : M, x ∈ U → ∃ (V : Opens M) (hVU : V ≤ U),
        x ∈ V ∧ (C.X n).map (homOfLE hVU).op s = 0 :=
  RingSheafification.ringSheafificationUnit_zero_iff_local_restrictions (C.X n) U s

end

end CodexAIGC.MixedHodge.RingSheafificationCochains

#check CodexAIGC.MixedHodge.RingSheafification.ringSheafificationUnit_zero_iff_local_restrictions
#check CodexAIGC.MixedHodge.RingSheafificationCochains.unitSectionsMap
#print axioms CodexAIGC.MixedHodge.RingSheafification.ringSheafificationUnit_locallySurjective
#print axioms CodexAIGC.MixedHodge.RingSheafification.ringSheafificationSection_localRepresentative
#print axioms CodexAIGC.MixedHodge.RingSheafification.ringSheafificationUnit_zero_iff_local_restrictions
#print axioms CodexAIGC.MixedHodge.RingSheafification.ringPresheaf_finite_germ_comparison
#print axioms CodexAIGC.MixedHodge.RingSheafification.ringSheafification_representative_germs
#print axioms CodexAIGC.MixedHodge.RingSheafificationCochains.unitSectionsMap
#print axioms CodexAIGC.MixedHodge.RingSheafificationCochains.unitSectionsMap_zero_iff_local_restrictions
