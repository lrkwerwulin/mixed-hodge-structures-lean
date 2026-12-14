import CodexAIGCPetersSteenbrinkCh02AnalyticModuleFunctors

/-! The actual sheaf of O-linear morphisms and the complexes used for
the local and global Ext in the analytic duality statements. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open NativeModuleSheaves

namespace ComplexRingedSpace

variable (A : ComplexRingedSpace) (F G : A.Modules)

private abbrev ringOn (U : Opens A.space) := A.ringSheaf.obj.obj (op U)

private abbrev familyComponent (V : Opens A.space) :=
  F.val.obj (op V) →ₗ[ringOn A V] G.val.obj (op V)

local instance familyComponentModule (U : Opens A.space) (V : {V : Opens A.space // V ≤ U}) :
    Module (ringOn A U) (familyComponent A F G V.val) := by
  letI : CommRing (ringOn A V.val) := inferInstanceAs (CommRing (A.structureSheaf.obj.obj (op V.val)))
  exact Module.compHom _ (A.ringSheaf.obj.map (homOfLE V.property).op).hom

private abbrev localFamily (U : Opens A.space) :=
  ∀ V : {V : Opens A.space // V ≤ U}, familyComponent A F G V.val

/-- Sections of the internal Hom are O-linear maps on all smaller
open sets, compatible with every restriction. -/
def compatibleHomFamilies (U : Opens A.space) : Submodule (ringOn A U) (localFamily A F G U) where
  carrier := { L | ∀ (V W : {V : Opens A.space // V ≤ U}) (h : W.val ≤ V.val)
    (x : F.val.obj (op V.val)),
    G.val.map ((homOfLE h).op) (L V x) = L W (F.val.map ((homOfLE h).op) x) }
  zero_mem' := by sorry
  add_mem' := by sorry
  smul_mem' := by sorry

private def compatibleHomModule (U : Opens A.space) : ModuleCat (ringOn A U) := by
  let P := compatibleHomFamilies A F G U
  letI : AddCommGroup P := Submodule.addCommGroup P
  letI : Module (ringOn A U) P := Submodule.module P
  exact ModuleCat.of (ringOn A U) P

private def homRestriction (U V : Opens A.space) (h : V ≤ U) :
    compatibleHomModule A F G U →ₗ[ringOn A U]
      (ModuleCat.restrictScalars (A.ringSheaf.obj.map (homOfLE h).op).hom).obj
        (compatibleHomModule A F G V) where
  toFun L := ⟨fun W => L.val ⟨W.val, W.property.trans h⟩, by sorry⟩
  map_add' := by intro L M; rfl
  map_smul' := by sorry

def sheafHomPresheaf : PresheafOfModules A.ringSheaf.obj where
  obj U := compatibleHomModule A F G U.unop
  map {U V} f := ModuleCat.ofHom (X := compatibleHomModule A F G U.unop)
    (Y := (ModuleCat.restrictScalars (A.ringSheaf.obj.map f).hom).obj
      (compatibleHomModule A F G V.unop))
    (homRestriction A F G U.unop V.unop (leOfHom f.unop))
  map_id := by sorry
  map_comp := by sorry

/-- The sheaf of actual local O-linear maps, with its O-module action. -/
def sheafHom : A.Modules := ⟨sheafHomPresheaf A F G, by sorry⟩

variable {G}

private def postcomposeHom {G H : A.Modules} (f : G ⟶ H) :
    sheafHom A F G ⟶ sheafHom A F H :=
  ⟨{
    app := fun U => ModuleCat.ofHom {
      toFun := fun L => ⟨fun V => ((f.val.app (op V.val)).hom).comp (L.val V), by sorry⟩
      map_add' := by sorry
      map_smul' := by sorry }
    naturality := by sorry }⟩

def sheafHomFunctor : A.Modules ⥤ A.Modules where
  obj G := sheafHom A F G
  map f := postcomposeHom A F f
  map_id := by sorry
  map_comp := by sorry

instance : (sheafHomFunctor A F).Additive where
  map_add := by sorry

/-- An injective replacement of a bounded below complex of actual
O-modules, with the comparison fixed as a cochain map. -/
structure CoherentInjectiveReplacement (D : CochainComplex.Plus A.Modules) where
  I : CochainComplex.Plus A.Modules
  comparison : D ⟶ I
  quasiIso : QuasiIso comparison.hom
  injectiveTerms : ∀ n : ℤ, Injective (I.obj.X n)

theorem exists_coherentInjectiveReplacement (D : CochainComplex.Plus A.Modules) :
    Nonempty (CoherentInjectiveReplacement A D) := by
  sorry

def internalDerivedHom (D : CochainComplex.Plus A.Modules) :
    CochainComplex.Plus A.Modules :=
  let I := (Classical.choice (exists_coherentInjectiveReplacement A D)).I
  ⟨((sheafHomFunctor A F).mapHomologicalComplex (.up ℤ)).obj I.obj, by
    obtain ⟨n, hn⟩ := I.property
    letI := hn
    exact ⟨n, inferInstance⟩⟩

/-- The local Ext sheaf is cohomology of the internal Hom complex. -/
def analyticLocalExt (D : CochainComplex.Plus A.Modules) (n : ℤ) :=
  (internalDerivedHom A F D).obj.homology n

/-- Global Ext is cohomology of the complex of whole-space O-linear
maps into the injective replacement. -/
def analyticGlobalExt (D : CochainComplex.Plus A.Modules) (n : ℤ) :=
  (((A.forgetToComplexModules ⋙ nativeGlobalSections ℂ A.space).mapHomologicalComplex (.up ℤ)).obj
    (internalDerivedHom A F D).obj).homology n

end ComplexRingedSpace
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
