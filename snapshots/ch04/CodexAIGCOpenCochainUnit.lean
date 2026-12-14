import CodexAIGCPetersSteenbrinkCh04CanonicalDirectImage

/-! The sheaf pullback unit along an open inclusion is the actual
restriction arrow on cochain complexes. Its constant-sheaf component uses
the same normalization as ordinary continuous pullback. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.OpenCochainUnit

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.OpenSectionsComparison

variable (R : Type) [CommRing R] {S : TopCat} (O : Opens S)

private abbrev j := O.inclusion'
private abbrev P := TopCat.Sheaf.pullback (ModuleCat R) (j O)
private abbrev Q := TopCat.Sheaf.pushforward (ModuleCat R) (j O)
private abbrev adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) (j O)
private abbrev Γ := nativeGlobalSections R S

def map (C : Complex R S) : C ⟶
    directImageComplex R (j O) (inverseImageComplex R (j O) C) :=
  CochainComplex.ofHom (fun n => (adj R O).unit.app (C.X n)) (by
    intro n
    simpa only [directImageComplex, inverseImageComplex, CochainComplex.of_d,
      Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] using
      ((adj R O).unit.naturality (C.d n (n+1))).symm)

theorem naturality {C D : Complex R S} (a : C ⟶ D) :
    a ≫ map R O D =
      map R O C ≫ directImageComplexMap R (j O) (inverseImageComplexMap R (j O) a) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (adj R O).unit.naturality (a.f n)

theorem constant_square :
    map R O (constantComplex R S) =
      Classical.choose (exists_constantDirectImageComplex R (j O)) ≫
        directImageComplexMap R (j O) (constantPullbackUnitComplex R (j O)) := by
  let C := constantComplex R S
  let A := constantSheaf R S
  let B := constantSheaf R (TopCat.of O)
  let η := (adj R O).unit
  let e := constantPullbackIso R (j O)
  let v := constantDirectImageUnit R (j O)
  let d := Classical.choose (exists_constantDirectImageComplex R (j O))
  let u := constantPullbackUnitComplex R (j O)
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = 0
  · subst n
    let s := singleObjXSelf (.up ℤ) 0 A
    let t := singleObjXSelf (.up ℤ) 0 B
    have he : η.app A ≫ (Q R O).map e.hom = v :=
      ((adj R O).homEquiv_unit _ _ _).symm.trans (((adj R O).homEquiv _ _).apply_symm_apply v)
    have hd : d.f 0 = s.hom ≫ v ≫ (Q R O).map t.inv :=
      (Classical.choose_spec (exists_constantDirectImageComplex R (j O))).1
    have hu : u.f 0 = t.hom ≫ e.inv ≫ (P R O).map s.inv :=
      (Classical.choose_spec (exists_constantPullbackUnitComplex R (j O))).1
    change η.app (C.X 0) = d.f 0 ≫ (Q R O).map (u.f 0)
    have hs : s.hom ≫ η.app A =
        η.app (C.X 0) ≫ (Q R O).map ((P R O).map s.hom) := η.naturality s.hom
    rw [hd, hu, ← he]
    simp only [Functor.map_comp, Category.assoc]
    have ht : (Q R O).map t.inv ≫ (Q R O).map t.hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    have hv : (Q R O).map e.hom ≫ (Q R O).map e.inv = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    simp only [reassoc_of% ht, reassoc_of% hv]
    rw [← Category.assoc s.hom, hs]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (constantSheaf R S) n hn).eq_of_src _ _

private def restrictTop : wholeSections S R ⟶ evaluationSheafFunctor R S O where
  app A := A.obj.map (homOfLE (show O ≤ ⊤ from le_top)).op
  naturality := by
    intro A B a
    exact (a.hom.naturality (homOfLE (show O ≤ ⊤ from le_top)).op).symm

def sections (C : Complex R S) :
    (((Γ R).mapHomologicalComplex (.up ℤ)).obj C) ⟶
      (((evaluationSheafFunctor R S O).mapHomologicalComplex (.up ℤ)).obj C) :=
  (NatTrans.mapHomologicalComplex ((globalSectionsWholeIso S R).hom ≫ restrictTop R O) (.up ℤ)).app C

private theorem component (A : ModuleSheaf R S) :
    (Γ R).map ((adj R O).unit.app A) ≫ (globalPushforwardIso R (j O) ((P R O).obj A)).hom ≫
      (OpenSectionsComparison.iso R O).hom.app A =
    (globalSectionsWholeIso S R).hom.app A ≫ (restrictTop R O).app A := by
  let v := (adj R O).unit.app A
  let B := (P R O).obj A
  let m := homOfLE (show O ≤ ⊤ from le_top)
  let eT : (Opens.map (j O)).obj ⊤ = ⊤ := by congr 1
  let eO := Opens.inclusion'_map_eq_top O
  let eqmap (u : Opens (TopCat.of O)) := B.obj.obj (op u)
  have hv : A.obj.map m.op ≫ v.hom.app (op O) =
      v.hom.app (op ⊤) ≫ B.obj.map ((Opens.map (j O)).map m).op := v.hom.naturality m.op
  have hr : A.obj.map m.op ≫ OpenSectionsComparison.unit R O A =
      v.hom.app (op ⊤) ≫ eqToHom (congrArg eqmap eT) := by
    unfold OpenSectionsComparison.unit
    change A.obj.map m.op ≫ v.hom.app (op O) ≫ eqToHom (congrArg eqmap eO) = _
    rw [← Category.assoc, hv, Category.assoc,
      NestedOpenSections.presheaf_map_to_top R B.obj eO eT ((Opens.map (j O)).map m)]
  have hΓ := (globalSectionsWholeIso S R).hom.naturality v
  change (Γ R).map v ≫ (globalSectionsWholeIso S R).hom.app ((Q R O).obj B) =
    (globalSectionsWholeIso S R).hom.app A ≫ v.hom.app (op ⊤) at hΓ
  rw [OpenSectionsComparison.iso_hom_app]
  haveI := OpenSectionsComparison.unit_isIso R O A
  change (Γ R).map v ≫
      ((globalSectionsWholeIso S R).hom.app ((Q R O).obj B) ≫
        eqToHom (congrArg eqmap eT) ≫ (globalSectionsWholeIso (TopCat.of O) R).inv.app B) ≫
        ((globalSectionsWholeIso (TopCat.of O) R).hom.app B ≫ inv (OpenSectionsComparison.unit R O A)) =
      (globalSectionsWholeIso S R).hom.app A ≫ A.obj.map m.op
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have hj := congrArg (fun t => t ≫ inv (OpenSectionsComparison.unit R O A)) hr
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hj
  rw [← Category.assoc ((Γ R).map v), hΓ, Category.assoc, ← hj]

theorem sections_square (C : Complex R S) :
    ((Γ R).mapHomologicalComplex (.up ℤ)).map (map R O C) ≫
      (globalPushforwardComplexIso R (j O) (inverseImageComplex R (j O) C)).hom ≫
        (openGlobalComplexIso R O C).hom = sections R O C := by
  apply HomologicalComplex.hom_ext
  intro n
  exact component R O (C.X n)

end CodexAIGC.OpenCochainUnit

#print axioms CodexAIGC.OpenCochainUnit.constant_square
#print axioms CodexAIGC.OpenCochainUnit.sections_square
