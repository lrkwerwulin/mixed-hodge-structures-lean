import CodexAIGCNativeSheafCoefficientFunctors
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! The actual native extension of module sheaves has the expected stalks.
All comparison maps are canonical colimit maps and sheafification units. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.NativeSheafScalarStalkIso
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
variable {R S : Type} [CommRing R] [CommRing S] (T : TopCat) (σ : R →+* S)

abbrev stalk (R : Type) [CommRing R] (x : T) : ModuleSheaf R T ⥤ ModuleCat R :=
  TopCat.Sheaf.forget (ModuleCat R) T ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat R) x

private def presheafIso (x : T) (A : ModuleSheaf R T) :
    (ModuleCat.extendScalars σ).obj ((stalk T R x).obj A) ≅
      (TopCat.Presheaf.stalkFunctor (ModuleCat S) x).obj
        (A.obj ⋙ ModuleCat.extendScalars σ) :=
  preservesColimitIso (ModuleCat.extendScalars σ) ((OpenNhds.inclusion x).op ⋙ A.obj)

/-- Stalk of extension is the genuine module extension of the original stalk. -/
def iso (x : T) (A : ModuleSheaf R T) :
    (ModuleCat.extendScalars σ).obj ((stalk T R x).obj A) ≅
      (stalk T S x).obj ((extend T σ).obj A) := by
  letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
    (X := T) x (ModuleCat S) (A.obj ⋙ ModuleCat.extendScalars σ)
  exact presheafIso T σ x A ≪≫ asIso
    ((TopCat.Presheaf.stalkFunctor (ModuleCat S) x).map
      (toSheafify (Opens.grothendieckTopology T) (A.obj ⋙ ModuleCat.extendScalars σ)))

/-- The chosen stalk identification commutes with every actual sheaf map. -/
theorem naturality (x : T) {A B : ModuleSheaf R T} (f : A ⟶ B) :
    (ModuleCat.extendScalars σ).map ((stalk T R x).map f) ≫ (iso T σ x B).hom =
      (iso T σ x A).hom ≫ (stalk T S x).map ((extend T σ).map f) := by
  let E := ModuleCat.extendScalars σ
  let P := TopCat.Presheaf.stalkFunctor (ModuleCat S) x
  let J := Opens.grothendieckTopology T
  let u := Functor.whiskerRight f.hom E
  have h := (preservesColimitNatIso E).hom.naturality
    (Functor.whiskerLeft (OpenNhds.inclusion x).op f.hom)
  change E.map ((stalk T R x).map f) ≫ (presheafIso T σ x B).hom =
    (presheafIso T σ x A).hom ≫ P.map u at h
  have hu := congrArg (fun v => P.map v) (toSheafify_naturality J u)
  simp only [Functor.map_comp] at hu
  change E.map ((stalk T R x).map f) ≫
      ((presheafIso T σ x B).hom ≫ P.map (toSheafify J (B.obj ⋙ E))) =
    ((presheafIso T σ x A).hom ≫ P.map (toSheafify J (A.obj ⋙ E))) ≫
      P.map (sheafifyMap J u)
  rw [← Category.assoc, h, Category.assoc, hu]
  exact (Category.assoc _ _ _).symm

/-- A functor-level form retains the same selected component maps. -/
def functorIso (x : T) :
    stalk T R x ⋙ ModuleCat.extendScalars σ ≅ extend T σ ⋙ stalk T S x :=
  NatIso.ofComponents (iso T σ x) (fun f => naturality T σ x f)

end CodexAIGC.NativeSheafScalarStalkIso
#print axioms CodexAIGC.NativeSheafScalarStalkIso.iso
#print axioms CodexAIGC.NativeSheafScalarStalkIso.naturality
#print axioms CodexAIGC.NativeSheafScalarStalkIso.functorIso
