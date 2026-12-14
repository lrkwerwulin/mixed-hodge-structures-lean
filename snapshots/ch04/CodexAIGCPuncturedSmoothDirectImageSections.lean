import CodexAIGCPuncturedHolomorphicSmoothForms
import CodexAIGCComplexSmoothRestrictionDifferential
import Mathlib.CategoryTheory.Whiskering

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace CodexAIGC.PuncturedSmoothDirectImageSections

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open AnalyticRealAtlas PuncturedHolomorphicSmoothForms

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

local instance atlasCharted : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance realManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

private abbrev imageOpen :=
  (Opens.isOpenEmbedding (X := X.space) D.openComplement).functor

private abbrev inverseOpen := Opens.map D.inclusion

private theorem image_inverse (V : Opens X.space) :
    (imageOpen D).obj ((inverseOpen D).obj V) = (intersection D).obj V := by
  ext x
  change x ∈ Subtype.val '' {y : D.openComplement | y.val ∈ V} ↔ x ∈ V ∧ x ∈ D.openComplement
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy,y.property⟩
  · rintro ⟨hV,hO⟩
    exact ⟨⟨x,hO⟩,hV,rfl⟩

private def opensIso : (intersection D).op ≅ (inverseOpen D).op ⋙ (imageOpen D).op :=
  NatIso.ofComponents (fun V => eqToIso (congrArg op (image_inverse D V.unop).symm))
    (fun {_ _} _ => Subsingleton.elim _ _)

def rawSmooth (p : ℕ) : ModuleSheaf ℂ (TopCat.of D.openComplement) :=
  ComplexSmoothGammaAcyclic.rawSheaf (M := D.openComplement) (𝓘(ℝ,Coordinates X)) p

/-- The actual smooth direct image is evaluated on the intersection with
the complement, in the original ambient coordinates. -/
def presheafIso (p : ℕ) :
    smoothPresheaf D p ≅
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion).obj (rawSmooth D p)).obj := by
  let P := ComplexSmoothPresheafResolution.presheaf (M := X.space) (𝓘(ℝ,Coordinates X)) p
  let e := ComplexSmoothOpenRestriction.presheafIso (M := X.space)
    (𝓘(ℝ,Coordinates X)) D.openComplement p
  change (intersection D).op ⋙ P ≅ (inverseOpen D).op ⋙
    ComplexSmoothPresheafResolution.presheaf (M := D.openComplement) (𝓘(ℝ,Coordinates X)) p
  exact Functor.isoWhiskerRight (opensIso D) P ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (inverseOpen D).op e

/-- The given holomorphic forms map to actual smooth forms by their
complex values on real tangent tuples. -/
def sheafMap (p : ℕ) :
    puncturedFormSheaf D p ⟶
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion).obj (rawSmooth D p) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).homEquiv _ _).symm
    (rawMap D p ≫ (presheafIso D p).hom)

def rawDifferential (p : ℕ) : rawSmooth D p ⟶ rawSmooth D (p+1) :=
  ObjectProperty.homMk (ComplexSmoothPresheafResolution.differential (M := D.openComplement)
    (𝓘(ℝ,Coordinates X)) p)

theorem presheafComm (p : ℕ) :
    smoothDifferential D p ≫ (presheafIso D (p+1)).hom =
    (presheafIso D p).hom ≫
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion).map (rawDifferential D p)).hom := by
  apply NatTrans.ext
  funext V
  let I := 𝓘(ℝ,Coordinates X)
  let δ := ComplexSmoothPresheafResolution.differential (M := X.space) I p
  let δ' := ComplexSmoothPresheafResolution.differential (M := D.openComplement) I p
  let a := (opensIso D).hom.app V
  let W := (inverseOpen D).op.obj V
  let P := ComplexSmoothPresheafResolution.presheaf (M := X.space) I
  let e := ComplexSmoothOpenRestriction.presheafIso (M := X.space) I D.openComplement
  have hN := δ.naturality a
  have hD := NatTrans.congr_app (ComplexSmoothRestrictionDifferential.comm I D.openComplement p) W
  have hIso (n : ℕ) : (presheafIso D n).hom.app V = (P n).map a ≫ (e n).hom.app W := by
    change (P n).map a ≫ (𝟙 _ ≫ (e n).hom.app W) = (P n).map a ≫ (e n).hom.app W
    exact congrArg (fun k => (P n).map a ≫ k) (Category.id_comp ((e n).hom.app W))
  change (smoothDifferential D p).app V ≫ (presheafIso D (p+1)).hom.app V =
    (presheafIso D p).hom.app V ≫
      (((TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion).map (rawDifferential D p)).hom.app V)
  rw [hIso (p+1),hIso p]
  change δ.app ((intersection D).op.obj V) ≫ ((P (p+1)).map a ≫ (e (p+1)).hom.app W) =
    ((P p).map a ≫ (e p).hom.app W) ≫ δ'.app W
  have hD' : δ.app (((inverseOpen D).op ⋙ (imageOpen D).op).obj V) ≫
      (e (p+1)).hom.app W = (e p).hom.app W ≫ δ'.app W := hD
  rw [← Category.assoc, ← hN, Category.assoc, hD', ← Category.assoc]

theorem sheafComm (p : ℕ) :
    puncturedDifferential D p ≫ sheafMap D (p+1) =
      sheafMap D p ≫ (TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion).map (rawDifferential D p) := by
  let a := sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let f := PuncturedHolomorphicSmoothForms.holomorphicDifferential D p
  let g := (TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion).map (rawDifferential D p)
  have hSrc : puncturedDifferential D p = (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map f := rfl
  rw [hSrc]
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right]
  change f ≫ (a.homEquiv _ _) (sheafMap D (p+1)) =
    (a.homEquiv _ _) (sheafMap D p) ≫ g.hom
  have h (n : ℕ) : (a.homEquiv _ _) (sheafMap D n) = rawMap D n ≫ (presheafIso D n).hom :=
    (a.homEquiv _ _).apply_symm_apply _
  rw [h (p+1),h p,← Category.assoc, ← PuncturedHolomorphicSmoothForms.comm, Category.assoc, presheafComm]
  rw [← Category.assoc]

#print axioms presheafIso
#print axioms presheafComm
#print axioms sheafComm
#print axioms sheafMap

end CodexAIGC.PuncturedSmoothDirectImageSections
