import CodexAIGCHolomorphicSmoothDifferentialProbe
import CodexAIGCComplexSmoothPresheafResolution
import Mathlib.CategoryTheory.Whiskering

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite Filter
open scoped Manifold ContDiff Topology
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.PuncturedHolomorphicSmoothForms

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.ManifoldDifferentialForms AnalyticRealAtlas

variable {X : AnalyticManifold}
local instance atlasCharted : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance realManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

private theorem inclusion_derivative {V W : Opens X.space} (h : W ≤ V) (y : W) :
    mfderiv (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X)) (Opens.inclusion h) y =
      ContinuousLinearMap.id ℝ (Coordinates X) := by
  have hs : ContMDiff (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X)) ∞ (Opens.inclusion h) :=
    contMDiff_inclusion h
  have hf := hs.mdifferentiableAt (by simp) (x := y)
  rw [hf.mfderiv]
  simp only [ModelWithCorners.range_eq_univ,fderivWithin_univ]
  have he : writtenInExtChartAt (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X)) y (Opens.inclusion h) =ᶠ[
      nhds (extChartAt (𝓘(ℝ,Coordinates X)) y y)] id := by
    filter_upwards [(isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y)] with z hz
    change chartAt (Coordinates X) y ((chartAt (Coordinates X) y).symm z) = z
    apply (chartAt (Coordinates X) y).right_inv
    simpa only [extChartAt,OpenPartialHomeomorph.extend_target,
      modelWithCornersSelf_coe_symm,Set.preimage_id,ModelWithCorners.range_eq_univ,
      Set.inter_univ] using hz
  rw [he.fderiv_eq]
  exact fderiv_id

theorem realization_restrict {V W : Opens X.space} (h : W ≤ V) (p : ℕ)
    (a : HolomorphicForm X V p) :
    HolomorphicFormSmoothSection.form X W p (formRestrict X h p a) =
      complexPullback (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X))
        (Opens.inclusion h) (contMDiff_inclusion h) (HolomorphicFormSmoothSection.form X V p a) := by
  apply ContMDiffSection.ext
  intro y
  ext v
  simp only [complexPullback_apply, inclusion_derivative h y]
  change HolomorphicFormSmoothSection.form X W p (formRestrict X h p a) y v =
    HolomorphicFormSmoothSection.form X V p a (Opens.inclusion h y) v
  have hValue (U : Opens X.space) (b : HolomorphicForm X U p) (u : U) (w : Fin p → Coordinates X) :
      HolomorphicFormSmoothSection.form X U p b u w =
        b.val (selectedAtlasChart X u.val) ((selectedAtlasChart X u.val).val u.val) w :=
    congrArg (fun c => c w) (HolomorphicChartRealDictionary.values_eq X U p b u)
  rw [hValue W _ y v, hValue V a (Opens.inclusion h y) v]
  let e := selectedAtlasChart X y.val
  have hye : y.val ∈ e.val.source := (Classical.choose_spec (X.covers y.val)).2
  have hz : e.val y.val ∈ chartDomain X W e := by
    refine ⟨e.val.map_source hye,?_⟩
    rw [Set.mem_preimage,e.val.left_inv hye,W.isOpen.interior_eq]
    exact y.property
  change (if e.val y.val ∈ chartDomain X W e then a.val e (e.val y.val) else 0) v = _
  rw [if_pos hz]

def intersection (D : SimpleNormalCrossingDivisor X) : Opens X.space ⥤ Opens X.space where
  obj V := V ⊓ D.openComplement
  map f := homOfLE (inf_le_inf_right _ (leOfHom f))

def smoothPresheaf (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    TopCat.Presheaf (ModuleCat ℂ) X.space :=
  (intersection D).op ⋙
    ComplexSmoothPresheafResolution.presheaf (M := X.space) (𝓘(ℝ,Coordinates X)) p

def rawMap (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    puncturedFormPresheaf D p ⟶ smoothPresheaf D p where
  app V := ModuleCat.ofHom (HolomorphicFormSmoothSection.linear X (V.unop ⊓ D.openComplement) p)
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact realization_restrict (inf_le_inf_right D.openComplement (leOfHom f.unop)) p a

def smoothDifferential (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    smoothPresheaf D p ⟶ smoothPresheaf D (p+1) :=
  Functor.whiskerLeft (intersection D).op
    (ComplexSmoothPresheafResolution.differential (M := X.space) (𝓘(ℝ,Coordinates X)) p)

def holomorphicDifferential (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    puncturedFormPresheaf D p ⟶ puncturedFormPresheaf D (p+1) where
  app V := ModuleCat.ofHom (formDerivative X ((V.unop : Set X.space) ∩ D.openComplement) p)
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    exact formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) p

theorem comm (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    rawMap D p ≫ smoothDifferential D p = holomorphicDifferential D p ≫ rawMap D (p+1) := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact HolomorphicSmoothDifferentialProbe.differential X (V.unop ⊓ D.openComplement) p a

#print axioms realization_restrict
#print axioms rawMap
#print axioms comm

end CodexAIGC.PuncturedHolomorphicSmoothForms
