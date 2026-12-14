import CodexAIGCPetersSteenbrinkCh04Sec03Statements

/-! Honest increasing filtrations without finite-in-each-degree bounds.
This extra scope is necessary for K_infinity: its filtration is exhaustive,
but need not become equal to a whole term at a finite weight.
The native Chapter III finite filtrations embed by an actual functor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients
open ExactFunctorFiltrations

structure GeneralWeight {R : Type} [CommRing R] {T : TopCat} (C : Complex R T) where
  step : ℤ → Subobject C
  monotone : Monotone step

def GeneralWeight.gradedInclusion {R : Type} [CommRing R] {T : TopCat}
    {C : Complex R T} (W : GeneralWeight C) (m : ℤ) :
    (W.step (m-1) : Complex R T) ⟶ (W.step m : Complex R T) :=
  Subobject.ofLE _ _ (W.monotone (by omega))

def GeneralWeight.graded {R : Type} [CommRing R] {T : TopCat}
    {C : Complex R T} (W : GeneralWeight C) (m : ℤ) : Complex R T :=
  cokernel (W.gradedInclusion m)

structure GeneralFilteredComplex (R : Type) [CommRing R] (T : TopCat) where
  complex : Complex R T
  boundedBelow : ∃ n : ℤ, complex.IsStrictlyGE n
  weight : GeneralWeight complex

structure GeneralFilteredMap {R : Type} [CommRing R] {T : TopCat}
    (C E : GeneralFilteredComplex R T) where
  chainMap : C.complex ⟶ E.complex
  weightMap : ∀ m, (C.weight.step m : Complex R T) ⟶ (E.weight.step m : Complex R T)
  comm : ∀ m, weightMap m ≫ (E.weight.step m).arrow =
    (C.weight.step m).arrow ≫ chainMap

def GeneralFilteredMap.id {R : Type} [CommRing R] {T : TopCat}
    (C : GeneralFilteredComplex R T) : GeneralFilteredMap C C where
  chainMap := 𝟙 _
  weightMap _ := 𝟙 _
  comm _ := by simp

def GeneralFilteredMap.comp {R : Type} [CommRing R] {T : TopCat}
    {C E G : GeneralFilteredComplex R T}
    (f : GeneralFilteredMap C E) (g : GeneralFilteredMap E G) : GeneralFilteredMap C G where
  chainMap := f.chainMap ≫ g.chainMap
  weightMap m := f.weightMap m ≫ g.weightMap m
  comm m := by
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]

theorem GeneralFilteredMap.ext {R : Type} [CommRing R] {T : TopCat}
    {C E : GeneralFilteredComplex R T} {f g : GeneralFilteredMap C E}
    (h : f.chainMap=g.chainMap) : f=g := by
  have hw : f.weightMap = g.weightMap := by
    funext m
    apply (cancel_mono (E.weight.step m).arrow).mp
    rw [f.comm, g.comm, h]
  cases f; cases g; cases h; cases hw; rfl

instance generalFilteredCategory (R : Type) [CommRing R] (T : TopCat) :
    Category (GeneralFilteredComplex R T) where
  Hom := GeneralFilteredMap
  id := GeneralFilteredMap.id
  comp := GeneralFilteredMap.comp
  id_comp f := by
    apply GeneralFilteredMap.ext
    exact Category.id_comp f.chainMap
  comp_id f := by
    apply GeneralFilteredMap.ext
    exact Category.comp_id f.chainMap
  assoc f g h := by
    apply GeneralFilteredMap.ext
    exact Category.assoc f.chainMap g.chainMap h.chainMap

def GeneralFilteredMap.gradedMap {R : Type} [CommRing R] {T : TopCat}
    {C E : GeneralFilteredComplex R T} (g : C ⟶ E) (m : ℤ) :
    C.weight.graded m ⟶ E.weight.graded m :=
  cokernel.map (C.weight.gradedInclusion m) (E.weight.gradedInclusion m)
    (g.weightMap (m-1)) (g.weightMap m) (by
      apply (cancel_mono (E.weight.step m).arrow).mp
      simp [GeneralWeight.gradedInclusion, Category.assoc, g.comm])

/-- Actual graded quasi-isomorphisms of actual complexes. -/
def generalFilteredQuasiIso (R : Type) [CommRing R] (T : TopCat) :
    MorphismProperty (GeneralFilteredComplex R T) :=
  fun _ _ g => ∀ m, QuasiIso (g.gradedMap m)

def nativeGeneralFilteredFunctor (R : Type) [CommRing R] (T : TopCat) :
    BoundedFiltered R T ⥤ GeneralFilteredComplex R T where
  obj C := {
    complex := C.complex
    boundedBelow := C.boundedBelow
    weight := ⟨C.weight.step,C.weight.monotone⟩ }
  map g := ⟨g.chainMap,g.weightMap,g.comm⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

theorem nativeGeneralFilteredFunctor_quasiIso (R : Type) [CommRing R] (T : TopCat)
    {C E : BoundedFiltered R T} (g : C ⟶ E) (hg : FilteredQuasiIso R T g) :
    generalFilteredQuasiIso R T ((nativeGeneralFilteredFunctor R T).map g) := by
  intro m
  exact hg m

instance generalRestrict_preservesMonomorphisms {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) : (restrictComplex T f).PreservesMonomorphisms := by
  dsimp only [restrictComplex]
  infer_instance

def generalRestricted {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (C : GeneralFilteredComplex S T) : GeneralFilteredComplex R T where
  complex := (restrictComplex T f).obj C.complex
  boundedBelow := (restrictPlus T f ⟨C.complex,C.boundedBelow⟩).property
  weight := {
    step := fun m => mappedSubobject (restrictComplex T f) (C.weight.step m)
    monotone := fun _ _ h => mappedSubobject_monotone _ (C.weight.monotone h) }

theorem exists_generalRestrictMap {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) {C E : GeneralFilteredComplex S T} (g : C ⟶ E) :
    ∃! u : generalRestricted f C ⟶ generalRestricted f E,
      u.chainMap = (restrictComplex T f).map g.chainMap := by
  let u : generalRestricted f C ⟶ generalRestricted f E := {
    chainMap := (restrictComplex T f).map g.chainMap
    weightMap m := (mappedSubobjectIso (restrictComplex T f) (C.weight.step m)).hom ≫
      (restrictComplex T f).map (g.weightMap m) ≫
      (mappedSubobjectIso (restrictComplex T f) (E.weight.step m)).inv
    comm m := by
      dsimp only [generalRestricted]
      simp only [Category.assoc, mappedSubobjectIso_inv_arrow]
      rw [← CategoryTheory.Functor.map_comp, g.comm, CategoryTheory.Functor.map_comp,
        ← Category.assoc, mappedSubobjectIso_hom_arrow] }
  refine ⟨u, rfl, ?_⟩
  intro v hv
  apply GeneralFilteredMap.ext
  exact hv

def generalRestrictFunctor {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) : GeneralFilteredComplex S T ⥤ GeneralFilteredComplex R T where
  obj := generalRestricted f
  map g := Classical.choose (exists_generalRestrictMap f g)
  map_id C := by
    apply GeneralFilteredMap.ext
    change (Classical.choose (exists_generalRestrictMap f (𝟙 C))).chainMap = 𝟙 _
    rw [(Classical.choose_spec (exists_generalRestrictMap f (𝟙 C))).1]
    exact (restrictComplex T f).map_id _
  map_comp g h := by
    apply GeneralFilteredMap.ext
    change (Classical.choose (exists_generalRestrictMap f (g ≫ h))).chainMap =
      (Classical.choose (exists_generalRestrictMap f g)).chainMap ≫
        (Classical.choose (exists_generalRestrictMap f h)).chainMap
    rw [(Classical.choose_spec (exists_generalRestrictMap f (g ≫ h))).1,
      (Classical.choose_spec (exists_generalRestrictMap f g)).1,
      (Classical.choose_spec (exists_generalRestrictMap f h)).1]
    exact (restrictComplex T f).map_comp _ _

def generalExtended {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) (C : GeneralFilteredComplex R T) :
    GeneralFilteredComplex S T := by
  letI := nativeFlatExtension_preservesHomology T f hf
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  letI : (extendComplex T f).PreservesMonomorphisms := by
    dsimp only [extendComplex]
    infer_instance
  exact {
    complex := (extendComplex T f).obj C.complex
    boundedBelow := ((extendPlusFunctor T f).obj ⟨C.complex,C.boundedBelow⟩).property
    weight := {
      step := fun m => mappedSubobject (extendComplex T f) (C.weight.step m)
      monotone := fun _ _ h => mappedSubobject_monotone _ (C.weight.monotone h) } }

theorem exists_generalExtendMap {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) {C E : GeneralFilteredComplex R T} (g : C ⟶ E) :
    ∃! u : generalExtended f hf C ⟶ generalExtended f hf E,
      u.chainMap = (extendComplex T f).map g.chainMap := by
  letI := nativeFlatExtension_preservesHomology T f hf
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  letI : (extendComplex T f).PreservesMonomorphisms := by
    dsimp only [extendComplex]
    infer_instance
  let u : generalExtended f hf C ⟶ generalExtended f hf E := {
    chainMap := (extendComplex T f).map g.chainMap
    weightMap m := (mappedSubobjectIso (extendComplex T f) (C.weight.step m)).hom ≫
      (extendComplex T f).map (g.weightMap m) ≫
      (mappedSubobjectIso (extendComplex T f) (E.weight.step m)).inv
    comm m := by
      dsimp only [generalExtended]
      simp only [Category.assoc, mappedSubobjectIso_inv_arrow]
      rw [← CategoryTheory.Functor.map_comp, g.comm, CategoryTheory.Functor.map_comp,
        ← Category.assoc, mappedSubobjectIso_hom_arrow] }
  refine ⟨u, rfl, ?_⟩
  intro v hv
  apply GeneralFilteredMap.ext
  exact hv

def generalExtendFunctor {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) : GeneralFilteredComplex R T ⥤ GeneralFilteredComplex S T where
  obj := generalExtended f hf
  map g := Classical.choose (exists_generalExtendMap f hf g)
  map_id C := by
    apply GeneralFilteredMap.ext
    change (Classical.choose (exists_generalExtendMap f hf (𝟙 C))).chainMap = 𝟙 _
    rw [(Classical.choose_spec (exists_generalExtendMap f hf (𝟙 C))).1]
    exact (extendComplex T f).map_id _
  map_comp g h := by
    apply GeneralFilteredMap.ext
    change (Classical.choose (exists_generalExtendMap f hf (g ≫ h))).chainMap =
      (Classical.choose (exists_generalExtendMap f hf g)).chainMap ≫
        (Classical.choose (exists_generalExtendMap f hf h)).chainMap
    rw [(Classical.choose_spec (exists_generalExtendMap f hf (g ≫ h))).1,
      (Classical.choose_spec (exists_generalExtendMap f hf g)).1,
      (Classical.choose_spec (exists_generalExtendMap f hf h)).1]
    exact (extendComplex T f).map_comp _ _

theorem generalExtendFunctor_quasiIso {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) {C E : GeneralFilteredComplex R T} (g : C ⟶ E)
    (hg : generalFilteredQuasiIso R T g) :
    generalFilteredQuasiIso S T ((generalExtendFunctor f hf).map g) := by
  letI := nativeFlatExtension_preservesHomology T f hf
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  let F := extendComplex T f
  letI : F.Additive := by
    dsimp only [F, extendComplex]
    infer_instance
  letI : F.PreservesMonomorphisms := by
    dsimp only [F, extendComplex]
    infer_instance
  letI : F.PreservesHomology := by
    dsimp only [F, extendComplex]
    infer_instance
  let u : generalExtended f hf C ⟶ generalExtended f hf E := (generalExtendFunctor f hf).map g
  have hu : u.chainMap = F.map g.chainMap :=
    (Classical.choose_spec (exists_generalExtendMap f hf g)).1
  have hw (k : ℤ) : u.weightMap k ≫ (mappedSubobjectIso F (E.weight.step k)).hom =
      (mappedSubobjectIso F (C.weight.step k)).hom ≫ F.map (g.weightMap k) := by
    apply (cancel_mono (F.map (E.weight.step k).arrow)).mp
    simp only [Category.assoc, mappedSubobjectIso_hom_arrow]
    rw [← CategoryTheory.Functor.map_comp, g.comm, CategoryTheory.Functor.map_comp,
      ← Category.assoc, mappedSubobjectIso_hom_arrow]
    exact (u.comm k).trans (congrArg (fun v => ((generalExtended f hf C).weight.step k).arrow ≫ v) hu)
  intro m
  let eC : (generalExtended f hf C).weight.graded m ≅ F.obj (C.weight.graded m) :=
    mappedSubquotientIso F (C.weight.step (m-1)) (C.weight.step m) (C.weight.monotone (by omega))
  let eE : (generalExtended f hf E).weight.graded m ≅ F.obj (E.weight.graded m) :=
    mappedSubquotientIso F (E.weight.step (m-1)) (E.weight.step m) (E.weight.monotone (by omega))
  have hC : cokernel.π ((generalExtended f hf C).weight.gradedInclusion m) ≫ eC.hom =
      (mappedSubobjectIso F (C.weight.step m)).hom ≫ F.map (cokernel.π (C.weight.gradedInclusion m)) :=
    mappedSubquotientIso_projection F (C.weight.step (m-1)) (C.weight.step m) _
  have hE : cokernel.π ((generalExtended f hf E).weight.gradedInclusion m) ≫ eE.hom =
      (mappedSubobjectIso F (E.weight.step m)).hom ≫ F.map (cokernel.π (E.weight.gradedInclusion m)) :=
    mappedSubquotientIso_projection F (E.weight.step (m-1)) (E.weight.step m) _
  have hs : eC.hom ≫ F.map (g.gradedMap m) = u.gradedMap m ≫ eE.hom := by
    apply (cancel_epi (cokernel.π ((generalExtended f hf C).weight.gradedInclusion m))).mp
    rw [← Category.assoc, hC, Category.assoc,
      ← CategoryTheory.Functor.map_comp]
    simp only [GeneralFilteredMap.gradedMap, cokernel.π_desc]
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← hw m]
    rw [Category.assoc, ← hE]
    simp only [cokernel.π_desc_assoc, Category.assoc]
  letI : QuasiIso (g.gradedMap m) := hg m
  haveI : QuasiIso (F.map (g.gradedMap m)) := by
    dsimp only [F, extendComplex]
    infer_instance
  exact quasiIso_of_arrow_mk_iso (F.map (g.gradedMap m))
    (u.gradedMap m) (Arrow.isoMk' _ _ eC eE hs).symm

def GeneralWeight.diagram {R : Type} [CommRing R] {T : TopCat}
    {C : Complex R T} (W : GeneralWeight C) : ℤ ⥤ Complex R T where
  obj m := W.step m
  map u := Subobject.ofLE _ _ (W.monotone (leOfHom u))
  map_id _m := Subobject.ofLE_refl _
  map_comp _f _g := (Subobject.ofLE_comp_ofLE _ _ _ _ _).symm

def GeneralWeight.cocone {R : Type} [CommRing R] {T : TopCat}
    {C : Complex R T} (W : GeneralWeight C) : Cocone W.diagram where
  pt := C
  ι := {
    app := fun m => (W.step m).arrow
    naturality _ _ _f := Subobject.ofLE_arrow _ }

/-- Exhaustiveness is a colimit property, not the false assertion that W is
eventually equal to a term of K_infinity in a finite weight. -/
def GeneralWeight.Exhaustive {R : Type} [CommRing R] {T : TopCat}
    {C : Complex R T} (W : GeneralWeight C) : Prop := Nonempty (IsColimit W.cocone)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
