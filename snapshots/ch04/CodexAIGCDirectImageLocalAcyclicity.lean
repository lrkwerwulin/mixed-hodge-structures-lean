import CodexAIGCSheafQuasiIsoNeighborhoodBasis
import CodexAIGCNativeAcyclicTermQuasiIsomorphisms
import CodexAIGCOpenRestrictionInjective
import CodexAIGCDirectImageCochainFunctor
import CodexAIGCNativeStrictReplacementComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex

namespace CodexAIGC.DirectImageLocalAcyclicity

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  MixedHodge.OpenSectionsComparison

variable (R : Type) [CommRing R] {S T : TopCat}

local instance gamma_additive (X : TopCat) : (nativeGlobalSections R X).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance restrict_additive (W : Opens S) :
    (TopCat.Sheaf.pullback (ModuleCat R) W.inclusion').Additive := by
  let F := TopCat.Sheaf.pullback (ModuleCat R) W.inclusion'
  letI : PreservesFiniteLimits F := by
    dsimp [F, TopCat.Sheaf.pullback]
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  exact Functor.additive_of_preserves_binary_products F

set_option maxHeartbeats 850000 in
/-- A quasi-isomorphism between complexes with acyclic restricted terms
induces a quasi-isomorphism on sections over the chosen open. -/
theorem sections_quasiIso (W : Opens S) {A B : CochainComplex.Plus (ModuleSheaf R S)}
    (u : A ⟶ B) [QuasiIso u.hom]
    (hA : ∀ n, NativeGlobalSectionsAcyclic R (TopCat.of W)
      ((TopCat.Sheaf.pullback (ModuleCat R) W.inclusion').obj (A.obj.X n)))
    (hB : ∀ n, NativeGlobalSectionsAcyclic R (TopCat.of W)
      ((TopCat.Sheaf.pullback (ModuleCat R) W.inclusion').obj (B.obj.X n))) :
    QuasiIso (((eval R W).mapHomologicalComplex (.up ℤ)).map u.hom) := by
  let F := TopCat.Sheaf.pullback (ModuleCat R) W.inclusion'
  let G := nativeGlobalSections R (TopCat.of W)
  letI : F.Additive := restrict_additive R W
  letI : G.Additive := gamma_additive R (TopCat.of W)
  letI : G.PreservesZeroMorphisms := inferInstance
  letI : F.IsLeftAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) W.inclusion').isLeftAdjoint
  letI : PreservesFiniteLimits F := by
    dsimp [F, TopCat.Sheaf.pullback]
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  letI : F.PreservesHomology := inferInstance
  let FC := F.mapHomologicalComplex (.up ℤ)
  let GC := G.mapHomologicalComplex (.up ℤ)
  let EC := (eval R W).mapHomologicalComplex (.up ℤ)
  let AP : CochainComplex.Plus (ModuleSheaf R (TopCat.of W)) :=
    ⟨FC.obj A.obj,by
      obtain ⟨N,hN⟩ := A.property
      letI : A.obj.IsStrictlyGE N := hN
      exact ⟨N,inferInstance⟩⟩
  let BP : CochainComplex.Plus (ModuleSheaf R (TopCat.of W)) :=
    ⟨FC.obj B.obj,by
      obtain ⟨N,hN⟩ := B.property
      letI : B.obj.IsStrictlyGE N := hN
      exact ⟨N,inferInstance⟩⟩
  let v : AP ⟶ BP := ObjectProperty.homMk (FC.map u.hom)
  letI : QuasiIso v.hom := HomologicalComplex.quasiIso_map_of_preservesHomology u.hom F
  letI : QuasiIso (GC.map v.hom) :=
    nativeGlobalSections_map_quasiIso_of_acyclic_terms R (TopCat.of W) v hA hB
  let e (C : CochainComplex (ModuleSheaf R S) ℤ) : GC.obj (FC.obj C) ≅ EC.obj C :=
    Hom.isoOfComponents (fun n => (MixedHodge.OpenSectionsComparison.iso R W).app (C.X n))
      (by
        intro i j hij
        exact ((MixedHodge.OpenSectionsComparison.iso R W).hom.naturality (C.d i j)).symm)
  have hSquare : (e A.obj).hom ≫ EC.map u.hom = GC.map v.hom ≫ (e B.obj).hom := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ((MixedHodge.OpenSectionsComparison.iso R W).hom.naturality (u.hom.f n)).symm
  letI : QuasiIso ((e A.obj).hom ≫ EC.map u.hom) := by
    rw [hSquare]
    infer_instance
  exact quasiIso_of_comp_left (e A.obj).hom (EC.map u.hom)

private theorem evaluate_directImage_quasiIso (f : S ⟶ T) (U : Opens T)
    {A B : CochainComplex (ModuleSheaf R S) ℤ} (u : A ⟶ B)
    (h : QuasiIso (((eval R (Opens.comap f.hom U)).mapHomologicalComplex (.up ℤ)).map u)) :
    QuasiIso (((eval R U).mapHomologicalComplex (.up ℤ)).map (directImageComplexMap R f u)) := by
  let F := (eval R U).mapHomologicalComplex (.up ℤ)
  let G := (eval R (Opens.comap f.hom U)).mapHomologicalComplex (.up ℤ)
  let e (C : CochainComplex (ModuleSheaf R S) ℤ) :
      F.obj (directImageComplex R f C) ≅ G.obj C :=
    Hom.isoOfComponents (fun _ => Iso.refl _) (by
      intro i j hij
      have hij' : i+1=j := hij
      subst j
      simp only [F,G,Iso.refl_hom,Category.id_comp,Category.comp_id,
        Functor.mapHomologicalComplex_obj_d,directImageComplex,CochainComplex.of_d] <;> rfl)
  have hSquare : F.map (directImageComplexMap R f u) ≫ (e B).hom =
      (e A).hom ≫ G.map u := by
    apply HomologicalComplex.hom_ext
    intro n
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    rfl
  letI : QuasiIso (G.map u) := h
  letI : QuasiIso (F.map (directImageComplexMap R f u) ≫ (e B).hom) := by
    rw [hSquare]
    infer_instance
  exact quasiIso_of_comp_right (F.map (directImageComplexMap R f u)) (e B).hom

set_option maxHeartbeats 900000 in
/-- Termwise acyclicity on a cofinal family of inverse-image opens
computes the actual direct image comparison to its chosen derived model. -/
theorem quasiIso (f : S ⟶ T) (A : CochainComplex.Plus (ModuleSheaf R S))
    (hA : ∀ (x : T) (V : Opens T), x ∈ V →
      ∃ U : Opens T, x ∈ U ∧ U ≤ V ∧ ∀ n : ℤ,
        NativeGlobalSectionsAcyclic R (TopCat.of (Opens.comap f.hom U))
          ((TopCat.Sheaf.pullback (ModuleCat R) (Opens.comap f.hom U).inclusion').obj
            (A.obj.X n))) :
    QuasiIso (directImageToDerived R f A) := by
  let I := NativeStrictReplacementComparison.chosenPlus R S A
  let a : A ⟶ I := NativeStrictReplacementComparison.augmentation R S A
  letI : A.obj.IsStrictlyGE (nativePlusLowerBound R S A) :=
    nativePlusLowerBound_isStrictlyGE R S A
  letI (n : ℤ) : Injective (I.obj.X n) := by
    change Injective ((nativePlusInjectiveComplex R S A).X n)
    exact nativeComplexInjectiveReplacement_degree_injective R S A.obj
      (nativePlusLowerBound R S A) n
  letI : QuasiIso a.hom := NativeStrictReplacementComparison.augmentation_quasiIso R S A
  change QuasiIso (directImageComplexMap R f a.hom)
  apply SheafQuasiIsoNeighborhoodBasis.quasiIso
  intro x V hx
  obtain ⟨U,hxU,hUV,hU⟩ := hA x V hx
  let W := Opens.comap f.hom U
  refine ⟨U,hxU,hUV,evaluate_directImage_quasiIso R f U a.hom ?_⟩
  apply sections_quasiIso R W a hU
  intro n m
  letI := OpenRestrictionInjective.pullback_injective R W (I.obj.X n)
  exact nativeHigherGlobalSections_injective R (TopCat.of W) _ m

#print axioms sections_quasiIso
#print axioms quasiIso

end CodexAIGC.DirectImageLocalAcyclicity