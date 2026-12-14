import CodexAIGCPetersSteenbrinkCh02AnalyticModuleSheaves

/-! Changes of space and of coefficients for the actual analytic
module sheaves used in the local dualizing construction. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Ch04 NativeModuleSheaves

namespace ComplexRingedSpace

variable (A : ComplexRingedSpace)

private def complexSections (F : A.Modules) (U : (Opens A.space)ᵒᵖ) : ModuleCat ℂ :=
  (ModuleCat.restrictScalars (A.scalar U.unop)).obj (F.val.obj U)

private def complexCoefficientPresheaf (F : A.Modules) :
    TopCat.Presheaf (ModuleCat ℂ) A.space where
  obj := complexSections A F
  map {U V} g := ModuleCat.ofHom (X := complexSections A F U) (Y := complexSections A F V) {
    toFun := fun x => F.val.map g x
    map_add' := by sorry
    map_smul' := by sorry }
  map_id := by sorry
  map_comp := by sorry

private def complexCoefficientSheaf (F : A.Modules) : ModuleSheaf ℂ A.space :=
  ⟨complexCoefficientPresheaf A F, by sorry⟩

/-- Retain the same underlying sections and restriction maps, using
their specified complex scalars. -/
def forgetToComplexModules : A.Modules ⥤ ModuleSheaf ℂ A.space where
  obj := complexCoefficientSheaf A
  map {F G} f := ObjectProperty.homMk {
    app U := ModuleCat.ofHom (X := complexSections A F U) (Y := complexSections A G U) {
      toFun := fun x => f.val.app U x
      map_add' := by sorry
      map_smul' := by sorry }
    naturality := by sorry }
  map_id := by sorry
  map_comp := by sorry

instance : (A.forgetToComplexModules).Additive where
  map_add := by sorry

/-- Restriction to an open is induced by the actual open-image functor. -/
def restrictModulesToOpen (U : Opens A.space) : A.Modules ⥤ (A.restrictOpen U).Modules := by
  let F := openImage A U
  let J := Opens.grothendieckTopology (A.restrictOpen U).space
  let K := Opens.grothendieckTopology A.space
  letI : F.IsContinuous J K := by sorry
  exact SheafOfModules.pushforward (F := F) (𝟙 ((F.sheafPushforwardContinuous RingCat J K).obj A.ringSheaf))

instance (U : Opens A.space) : (A.restrictModulesToOpen U).Additive where
  map_add := by sorry

end ComplexRingedSpace

variable {A B : ComplexRingedSpace} (f : A.space ⟶ B.space)
  (ρ : B.structureSheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj A.structureSheaf)

/-- Direct image of O-module sheaves uses the given map of structure rings. -/
def analyticModulePushforward : A.Modules ⥤ B.Modules := by
  let F := Opens.map f
  let J := Opens.grothendieckTopology B.space
  let K := Opens.grothendieckTopology A.space
  let i : B.ringSheaf ⟶ (F.sheafPushforwardContinuous RingCat J K).obj A.ringSheaf :=
    ObjectProperty.homMk (Functor.whiskerRight ρ.hom (forget₂ CommRingCat RingCat))
  exact SheafOfModules.pushforward i

instance : (analyticModulePushforward f ρ).Additive where
  map_add := by sorry

variable {X : AnalyticManifold}

/-- Holomorphic forms with their O-module structure. Their sections are
the actual holomorphic forms, with multiplication by the pointwise value
of a section of O. -/
structure HolomorphicModuleForms (X : AnalyticManifold) (p : ℕ) where
  sheaf : (manifoldRinged X).Modules
  forms : ∀ U : Opens X.space,
    sheaf.val.obj (op U) ≃+ HolomorphicForm X U p
  restriction : ∀ {U V : Opens X.space} (f : op U ⟶ op V) (a : sheaf.val.obj (op U)),
    forms V (sheaf.val.map f a) = formRestrict X (leOfHom f.unop) p (forms U a)
  multiplication : ∀ (U : Opens X.space) (u : (manifoldRinged X).ringSheaf.obj.obj (op U))
    (a : sheaf.val.obj (op U)) (e : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X U e),
    let f : (manifoldAsVManifold X).holomorphicFunctions U := u
    (forms U (u • a)).val e z =
      f.val ⟨e.val.symm z, interior_subset hz.2⟩ • (forms U a).val e z

theorem exists_holomorphicModuleForms (X : AnalyticManifold) (p : ℕ) :
    Nonempty (HolomorphicModuleForms X p) := by
  sorry

def holomorphicModuleForms (X : AnalyticManifold) (p : ℕ) : (manifoldRinged X).Modules :=
  (Classical.choice (exists_holomorphicModuleForms X p)).sheaf

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
