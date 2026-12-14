import CodexAIGCChartSectionDeRhamComplex
import CodexAIGCPuncturedSmoothDirectImageComplex
import CodexAIGCPuncturedFormGluing
import CodexAIGCOpenSectionsComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open scoped Manifold ContDiff

namespace CodexAIGC.PuncturedSmoothSectionComparison

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves MixedHodge
open AnalyticRealAtlas PuncturedHolomorphicSmoothForms PuncturedSmoothDirectImageSections
open PuncturedSmoothDirectImageComplex

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
local instance : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

private abbrev G := TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion
local instance : (G D).Additive where
  map_add := by intros; rfl

private abbrev F (W : Opens X.space) := OpenSectionsComparison.eval ℂ W

private abbrev B :=
  ComplexSmoothAugmentation.sheafComplex (M := D.openComplement) (𝓘(ℝ,Coordinates X))

private abbrev A := sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)

private def sourceComponent (W : Opens X.space) (p : ℕ) :
    (ChartSectionDeRhamComplex.holomorphic X (W ⊓ D.openComplement)).X p ≅
      (((F W).mapHomologicalComplex (.up ℕ)).obj (puncturedDeRhamNat D)).X p := by
  let η := (A (X := X)).unit.app (puncturedFormPresheaf D p)
  letI : IsIso η := isIso_toSheafify _ (PuncturedFormGluing.isSheaf X D p)
  exact asIso (η.app (op W))

private theorem sourceComm (W : Opens X.space) (p : ℕ) :
    (ChartSectionDeRhamComplex.holomorphic X (W ⊓ D.openComplement)).d p (p+1) ≫
      (sourceComponent D W (p+1)).hom =
    (sourceComponent D W p).hom ≫
      (((F W).mapHomologicalComplex (.up ℕ)).obj (puncturedDeRhamNat D)).d p (p+1) := by
  simp only [ChartSectionDeRhamComplex.holomorphic,Functor.mapHomologicalComplex_obj_d,
    puncturedDeRhamNat,CochainComplex.of_d]
  change (holomorphicDifferential D p).app (op W) ≫
      ((A (X := X)).unit.app (puncturedFormPresheaf D (p+1))).app (op W) =
    ((A (X := X)).unit.app (puncturedFormPresheaf D p)).app (op W) ≫
      (puncturedDifferential D p).hom.app (op W)
  exact NatTrans.congr_app ((A (X := X)).unit.naturality (holomorphicDifferential D p)) (op W)

private def sourceIso (W : Opens X.space) :
    ChartSectionDeRhamComplex.holomorphic X (W ⊓ D.openComplement) ≅
      ((F W).mapHomologicalComplex (.up ℕ)).obj (puncturedDeRhamNat D) :=
  Hom.isoOfComponents (sourceComponent D W) (by
    intro i j hij
    have h : i+1=j := hij
    subst j
    exact (sourceComm D W i).symm)

private def targetComponent (W : Opens X.space) (p : ℕ) :
    (ChartSectionDeRhamComplex.smooth X (W ⊓ D.openComplement)).X p ≅
      (((F W).mapHomologicalComplex (.up ℕ)).obj
        (((G D).mapHomologicalComplex (.up ℕ)).obj (B D))).X p :=
  asIso ((presheafIso D p).hom.app (op W)) ≪≫ (F W).mapIso ((G D).mapIso (rawIso D p).symm)

private theorem targetComm (W : Opens X.space) (p : ℕ) :
    (ChartSectionDeRhamComplex.smooth X (W ⊓ D.openComplement)).d p (p+1) ≫
      (targetComponent D W (p+1)).hom =
    (targetComponent D W p).hom ≫
      (((F W).mapHomologicalComplex (.up ℕ)).obj
        (((G D).mapHomologicalComplex (.up ℕ)).obj (B D))).d p (p+1) := by
  simp only [ChartSectionDeRhamComplex.smooth,Functor.mapHomologicalComplex_obj_d,CochainComplex.of_d]
  let Q := G D ⋙ F W
  let i (n : ℕ) := (presheafIso D n).hom.app (op W)
  let d := (smoothDifferential D p).app (op W)
  have h : d ≫ i (p+1) = i p ≫ Q.map (rawDifferential D p) :=
    NatTrans.congr_app (presheafComm D p) (op W)
  change d ≫ (i (p+1) ≫ Q.map (rawIso D (p+1)).inv) =
    (i p ≫ Q.map (rawIso D p).inv) ≫ Q.map ((B D).d p (p+1))
  rw [← Category.assoc, h, Category.assoc, ← Q.map_comp, rawInvComm, Q.map_comp, Category.assoc]

private def targetIso (W : Opens X.space) :
    ChartSectionDeRhamComplex.smooth X (W ⊓ D.openComplement) ≅
      ((F W).mapHomologicalComplex (.up ℕ)).obj (((G D).mapHomologicalComplex (.up ℕ)).obj (B D)) :=
  Hom.isoOfComponents (targetComponent D W) (by
    intro i j hij
    have h : i+1=j := hij
    subst j
    exact (targetComm D W i).symm)

private theorem mapComm (W : Opens X.space) :
    ChartSectionDeRhamComplex.compare X (W ⊓ D.openComplement) ≫ (targetIso D W).hom =
      (sourceIso D W).hom ≫ ((F W).mapHomologicalComplex (.up ℕ)).map (naturalMap D) := by
  apply HomologicalComplex.hom_ext
  intro p
  let a := A (X := X)
  let n := (rawMap D p).app (op W)
  let i := (presheafIso D p).hom.app (op W)
  let η := (a.unit.app (puncturedFormPresheaf D p)).app (op W)
  let k := (sheafMap D p).hom.app (op W)
  let e := (F W).map ((G D).map (rawIso D p).inv)
  have hh : (a.homEquiv _ _) (sheafMap D p) = rawMap D p ≫ (presheafIso D p).hom :=
    (a.homEquiv _ _).apply_symm_apply _
  have h : η ≫ k = n ≫ i := NatTrans.congr_app
    ((a.homEquiv_unit (puncturedFormPresheaf D p) _ (sheafMap D p)).symm.trans hh) (op W)
  change n ≫ (i ≫ e) = η ≫ (F W).map (sheafMap D p ≫ (G D).map (rawIso D p).inv)
  rw [Functor.map_comp]
  change n ≫ (i ≫ e) = η ≫ (k ≫ e)
  rw [← Category.assoc, ← Category.assoc, h]

theorem quasiIso (W : Opens X.space)
    (h : QuasiIso (ChartSectionDeRhamComplex.compare X (W ⊓ D.openComplement))) :
    QuasiIso (((F W).mapHomologicalComplex (.up ℕ)).map (naturalMap D)) := by
  letI := h
  letI : QuasiIso ((sourceIso D W).hom ≫ ((F W).mapHomologicalComplex (.up ℕ)).map (naturalMap D)) := by
    rw [← mapComm]
    infer_instance
  exact quasiIso_of_comp_left (sourceIso D W).hom _

#print axioms quasiIso

end CodexAIGC.PuncturedSmoothSectionComparison
