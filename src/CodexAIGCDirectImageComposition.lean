import CodexAIGCPetersSteenbrinkCh04DerivedCohomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.DirectImageComposition
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
  MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S T B : TopCat} (f : S ⟶ T) (g : T ⟶ B)

def complexIso (C : CochainComplex (ModuleSheaf R S) ℤ) :
    directImageComplex R g (directImageComplex R f C) ≅ directImageComplex R (f ≫ g) C :=
  Hom.isoOfComponents (fun n => Iso.refl _) (by
    intro i j hij
    have hj : i+1=j := hij
    subst j
    simp [directImageComplex,CochainComplex.of.d]
    rfl)

theorem complexIso_hom_f (C : CochainComplex (ModuleSheaf R S) ℤ) (n : ℤ) :
    (complexIso R f g C).hom.f n = 𝟙 _ := rfl

theorem complex_d (C : CochainComplex (ModuleSheaf R S) ℤ) (i j : ℤ) (h : i+1=j) :
    (directImageComplex R f C).d i j = (TopCat.Sheaf.pushforward (ModuleCat R) f).map (C.d i j) := by
  subst j
  simp [directImageComplex,CochainComplex.of.d]

theorem map_comp {C D E : CochainComplex (ModuleSheaf R S) ℤ} (u : C ⟶ D) (v : D ⟶ E) :
    directImageComplexMap R f (u ≫ v) = directImageComplexMap R f u ≫ directImageComplexMap R f v := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (TopCat.Sheaf.pushforward (ModuleCat R) f).map_comp (u.f n) (v.f n)

def mapHomotopy {C D : CochainComplex (ModuleSheaf R S) ℤ} {u v : C ⟶ D}
    (h : Homotopy u v) : Homotopy (directImageComplexMap R f u) (directImageComplexMap R f v) := by
  let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  let H := F.mapHomotopy h
  refine { hom := H.hom, zero := H.zero, comm := ?_ }
  intro i
  have hc := H.comm i
  have hnext : (ComplexShape.up ℤ).Rel i (i+1) := rfl
  have hprev : (ComplexShape.up ℤ).Rel (i-1) i := by dsimp; omega
  rw [dNext_eq _ hnext,prevD_eq _ hprev] at hc ⊢
  rw [complex_d R f C i (i+1) rfl,complex_d R f D (i-1) i (by omega)]
  exact hc

theorem complexIso_naturality {C D : CochainComplex (ModuleSheaf R S) ℤ} (u : C ⟶ D) :
    directImageComplexMap R g (directImageComplexMap R f u) ≫ (complexIso R f g D).hom =
      (complexIso R f g C).hom ≫ directImageComplexMap R (f ≫ g) u := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f,complexIso_hom_f,Category.comp_id,Category.id_comp]
  rfl

theorem globalIso_naturality {C D : CochainComplex (ModuleSheaf R S) ℤ} (u : C ⟶ D) :
    ((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map
        (directImageComplexMap R f u) ≫ (globalPushforwardComplexIso R f D).hom =
    (globalPushforwardComplexIso R f C).hom ≫
      ((nativeGlobalSections R S).mapHomologicalComplex (.up ℤ)).map u := by
  apply HomologicalComplex.hom_ext
  intro n
  have hT := (globalSectionsWholeIso T R).hom.naturality
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (u.f n))
  have hS := (globalSectionsWholeIso S R).inv.naturality (u.f n)
  change (nativeGlobalSections R T).map
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (u.f n)) ≫
      ((globalSectionsWholeIso T R).hom.app _ ≫ (globalSectionsWholeIso S R).inv.app _) =
    ((globalSectionsWholeIso T R).hom.app _ ≫ (globalSectionsWholeIso S R).inv.app _) ≫
      (nativeGlobalSections R S).map (u.f n)
  rw [← Category.assoc,hT,Category.assoc]
  have hS' : (wholeSections T R).map
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (u.f n)) ≫
        (globalSectionsWholeIso S R).inv.app (D.X n) =
      (globalSectionsWholeIso S R).inv.app (C.X n) ≫ (nativeGlobalSections R S).map (u.f n) := hS
  have hh := congrArg (fun t => (globalSectionsWholeIso T R).hom.app
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (C.X n)) ≫ t) hS'
  simpa only [Category.assoc] using hh

theorem globalIso_comp (C : CochainComplex (ModuleSheaf R S) ℤ) :
    ((nativeGlobalSections R B).mapHomologicalComplex (.up ℤ)).map (complexIso R f g C).hom ≫
      (globalPushforwardComplexIso R (f ≫ g) C).hom =
    (globalPushforwardComplexIso R g (directImageComplex R f C)).hom ≫
      (globalPushforwardComplexIso R f C).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  change (nativeGlobalSections R B).map (𝟙 _) ≫
      (globalPushforwardIso R (f ≫ g) (C.X n)).hom =
    (globalPushforwardIso R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (C.X n))).hom ≫
      (globalPushforwardIso R f (C.X n)).hom
  rw [CategoryTheory.Functor.map_id,Category.id_comp]
  let A := (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (C.X n)
  let P := (TopCat.Sheaf.pushforward (ModuleCat R) g).obj A
  let Q := (TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g)).obj (C.X n)
  change (globalSectionsWholeIso B R).hom.app Q ≫ (globalSectionsWholeIso S R).inv.app (C.X n) =
    ((globalSectionsWholeIso B R).hom.app P ≫ (globalSectionsWholeIso T R).inv.app A) ≫
      (globalSectionsWholeIso T R).hom.app A ≫ (globalSectionsWholeIso S R).inv.app (C.X n)
  have hT : (globalSectionsWholeIso T R).inv.app A ≫
      (globalSectionsWholeIso T R).hom.app A = 𝟙 _ :=
    ((globalSectionsWholeIso T R).app A).inv_hom_id
  simp only [Category.assoc,reassoc_of% hT,Category.id_comp]
  rfl

theorem sections_comp (C : CochainComplex (ModuleSheaf R S) ℤ)
    (D : CochainComplex (ModuleSheaf R T) ℤ) (E : CochainComplex (ModuleSheaf R B) ℤ)
    (l : D ⟶ directImageComplex R f C) (m : E ⟶ directImageComplex R g D) :
    ((nativeGlobalSections R B).mapHomologicalComplex (.up ℤ)).map
        (m ≫ directImageComplexMap R g l ≫ (complexIso R f g C).hom) ≫
      (globalPushforwardComplexIso R (f ≫ g) C).hom =
    (((nativeGlobalSections R B).mapHomologicalComplex (.up ℤ)).map m ≫
      (globalPushforwardComplexIso R g D).hom) ≫
    (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map l ≫
      (globalPushforwardComplexIso R f C).hom) := by
  let G := (nativeGlobalSections R B).mapHomologicalComplex (.up ℤ)
  simp only [CategoryTheory.Functor.map_comp,Category.assoc]
  rw [globalIso_comp R f g C]
  rw [reassoc_of% (globalIso_naturality R g l)]

def lift_comp_homotopy
    {CS IS : CochainComplex (ModuleSheaf R S) ℤ}
    {CT IT : CochainComplex (ModuleSheaf R T) ℤ}
    {CB IB : CochainComplex (ModuleSheaf R B) ℤ}
    (aS : CS ⟶ IS) (aT : CT ⟶ IT) (aB : CB ⟶ IB)
    (vf : CT ⟶ directImageComplex R f CS)
    (vg : CB ⟶ directImageComplex R g CT)
    (vfg : CB ⟶ directImageComplex R (f ≫ g) CS)
    (hv : vfg = vg ≫ directImageComplexMap R g vf ≫ (complexIso R f g CS).hom)
    (lf : IT ⟶ directImageComplex R f IS) (lg : IB ⟶ directImageComplex R g IT)
    (hf : Homotopy (aT ≫ lf) (vf ≫ directImageComplexMap R f aS))
    (hg : Homotopy (aB ≫ lg) (vg ≫ directImageComplexMap R g aT)) :
    Homotopy (aB ≫ (lg ≫ directImageComplexMap R g lf ≫ (complexIso R f g IS).hom))
      (vfg ≫ directImageComplexMap R (f ≫ g) aS) := by
  let E := complexIso R f g IS
  have h1 : Homotopy (aB ≫ (lg ≫ directImageComplexMap R g lf ≫ E.hom))
      ((vg ≫ directImageComplexMap R g aT) ≫ directImageComplexMap R g lf ≫ E.hom) := by
    have h := hg.compRight (directImageComplexMap R g lf ≫ E.hom)
    simpa only [Category.assoc] using h
  have h2 : Homotopy
      ((vg ≫ directImageComplexMap R g aT) ≫ directImageComplexMap R g lf ≫ E.hom)
      (vg ≫ directImageComplexMap R g (vf ≫ directImageComplexMap R f aS) ≫ E.hom) := by
    have h := ((mapHomotopy R g hf).compLeft vg).compRight E.hom
    rw [map_comp] at h
    simpa only [Category.assoc] using h
  have hb : vg ≫ directImageComplexMap R g (vf ≫ directImageComplexMap R f aS) ≫ E.hom =
      vfg ≫ directImageComplexMap R (f ≫ g) aS := by
    rw [map_comp]
    simp only [Category.assoc]
    rw [complexIso_naturality R f g aS]
    have hh := congrArg (fun v => v ≫ directImageComplexMap R (f ≫ g) aS) hv.symm
    simpa only [Category.assoc] using hh
  exact h1.trans (h2.trans (Homotopy.ofEq hb))

end CodexAIGC.DirectImageComposition
