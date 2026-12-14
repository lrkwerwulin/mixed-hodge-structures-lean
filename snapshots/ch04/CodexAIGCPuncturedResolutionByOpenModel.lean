import CodexAIGCAdjunctionCochainComparison
import CodexAIGCOpenSheafCounit
import CodexAIGCDirectImageResolutionTransfer
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex

namespace CodexAIGC.PuncturedResolutionByOpenModel

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev L := TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion
private abbrev R := TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion
private abbrev a := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion

local instance : (R D).Additive where
  map_add := by intros; rfl

local instance : (L D).IsLeftAdjoint := (a D).isLeftAdjoint

local instance : PreservesFiniteLimits (L D) := by
  let W := D.openComplement
  change PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat ℂ) W.inclusion')
  dsimp [TopCat.Sheaf.pullback]
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

local instance : (L D).Additive := Functor.additive_of_preserves_binary_products _

private abbrev Lz := (L D).mapHomologicalComplex (.up ℤ)
private abbrev Rz := (R D).mapHomologicalComplex (.up ℤ)

private def inverseNativeIso (C : CochainComplex (ModuleSheaf ℂ X.space) ℤ) :
    inverseImageComplex ℂ D.inclusion C ≅ (Lz D).obj C :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have h : i+1=j := hij
    subst j
    simp only [Iso.refl_hom,Category.id_comp,Category.comp_id,inverseImageComplex,
      CochainComplex.of_d,Functor.mapHomologicalComplex_obj_d])

private theorem open_counit (F : ModuleSheaf ℂ (TopCat.of D.openComplement)) :
    IsIso ((a D).counit.app F) := by
  exact OpenSheafCounit.isIso ℂ D.openComplement.isOpenEmbedding F

/-- A quasi-isomorphism from the original ambient punctured complex to the
ordinary direct image of an acyclic open model proves the canonical
punctured holomorphic direct-image comparison. -/
theorem quasiIso {B : CochainComplex.Plus (ModuleSheaf ℂ (TopCat.of D.openComplement))}
    (v : (puncturedPlus D).obj ⟶ directImageComplex ℂ D.inclusion B.obj) [QuasiIso v]
    (hB : QuasiIso (directImageToDerived ℂ D.inclusion B)) :
    QuasiIso (directImageToDerived ℂ D.inclusion (openHolomorphicDeRhamPlus D)) := by
  let C := (puncturedPlus D).obj
  let E := (openHolomorphicDeRhamPlus D).obj
  let adj := AdjunctionCochainComparison.adj (a D)
  let e : E ≅ (Lz D).obj C := inverseNativeIso D C
  let v' : C ⟶ (Rz D).obj B.obj :=
    v ≫ (DirectImageCochainFunctor.nativeIso ℂ D.inclusion B.obj).hom
  letI : QuasiIso v' := by unfold v'; infer_instance
  letI (K : CochainComplex (ModuleSheaf ℂ (TopCat.of D.openComplement)) ℤ) (n : ℤ) :
      IsIso ((adj.counit.app K).f n) := open_counit D (K.X n)
  letI (K : CochainComplex (ModuleSheaf ℂ (TopCat.of D.openComplement)) ℤ) :
      IsIso (adj.counit.app K) := Hom.isIso_of_components (adj.counit.app K)
  letI : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  let hR := adj.fullyFaithfulROfIsIsoCounit
  letI : (Rz D).Full := hR.full
  letI : (Rz D).Faithful := hR.faithful
  let eC : C ≅ (Rz D).obj ((Lz D).obj C) :=
    Classical.choice (punctured_directImage_iso D) ≪≫
      DirectImageCochainFunctor.nativeIso ℂ D.inclusion E ≪≫ (Rz D).mapIso e
  letI : IsIso (adj.unit.app C) := adj.isIso_unit_app_of_iso eC
  let u' := (adj.homEquiv C B.obj).symm v'
  have hUnit : adj.unit.app C ≫ (Rz D).map u' = v' :=
    (adj.homEquiv_unit C B.obj u').symm.trans ((adj.homEquiv C B.obj).apply_symm_apply v')
  letI : QuasiIso (adj.unit.app C ≫ (Rz D).map u') := hUnit ▸ inferInstance
  letI : QuasiIso ((Rz D).map u') := quasiIso_of_comp_left (adj.unit.app C) _
  letI : QuasiIso u' :=
    AdjunctionCochainComparison.quasiIso_of_map (a D) (open_counit D) u' inferInstance
  let u := e.hom ≫ u'
  letI : QuasiIso u := by unfold u; infer_instance
  letI : QuasiIso ((Rz D).map u) := by
    unfold u
    rw [Functor.map_comp]
    infer_instance
  have hMap : QuasiIso (directImageComplexMap ℂ D.inclusion u) := by
    haveI : QuasiIso (directImageComplexMap ℂ D.inclusion u ≫
        (DirectImageCochainFunctor.nativeIso ℂ D.inclusion B.obj).hom) := by
      rw [DirectImageCochainFunctor.nativeIso_naturality]
      infer_instance
    exact quasiIso_of_comp_right (directImageComplexMap ℂ D.inclusion u)
      (DirectImageCochainFunctor.nativeIso ℂ D.inclusion B.obj).hom
  exact DirectImageResolutionTransfer.quasiIso ℂ D.inclusion u hMap hB

#print axioms quasiIso

end CodexAIGC.PuncturedResolutionByOpenModel
