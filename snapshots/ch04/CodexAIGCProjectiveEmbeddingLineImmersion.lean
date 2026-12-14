import CodexAIGCChosenProjectiveLineCoordinates
import CodexAIGCAnalyticImmersionCoordinates
import CodexAIGCHolomorphicMapComposition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Filter Set Topology
open scoped CodexAIGC.ProjectiveLineCoordinates

namespace CodexAIGC.ChosenProjectiveLineCoordinates

open MixedHodge.PetersSteenbrink.Ch04
open ProjectiveAnalyticSpace ProjectiveLineCoordinates

variable {n : ℕ} (M : ProjectiveSpaceModel n)

/-- The map to the actual manifold of complex lines, for the given projective model. -/
def lineMap : M.variety.analytic.space ⟶ (ProjectiveAnalyticSpace.manifold n).space :=
  TopCat.ofHom ⟨M.lines, lines_continuous M⟩

private theorem in_chart (i : Fin (n + 1)) (x : M.variety.analytic.space)
    (hx : x ∈ (M.chart i).val.source) :
    (ProjectiveAnalyticSpace.chart i).val (lineMap M x) =
      coordinateEquiv M ((M.chart i).val x) := by
  change rawChart i (M.lines x) = _
  rw [lines_eq_affineInclusion M i x hx]
  change rawChart i ((rawChart i).symm _) = _
  exact (rawChart i).right_inv (by simp)

theorem lineMap_holomorphic :
    IsHolomorphicMap M.variety.analytic (ProjectiveAnalyticSpace.manifold n) (lineMap M) := by
  intro e g z hz
  let x := e.val.symm z
  obtain ⟨i, hi⟩ := chartSource_covers (M.lines x)
  let a := M.chart i
  let b := ProjectiveAnalyticSpace.chart i
  have ha : x ∈ a.val.source := (M.chart_source i x).mpr hi
  have hb : lineMap M x ∈ b.val.source := (ProjectiveAnalyticSpace.chart_source i).symm ▸ hi
  let u : Coordinates M.variety.analytic → Coordinates M.variety.analytic :=
    fun w => a.val (e.val.symm w)
  let v : Coordinates M.variety.analytic → Fin n → ℂ :=
    fun w => coordinateEquiv M (u w)
  let t : (Fin n → ℂ) → Fin n → ℂ := fun w => g.val (b.val.symm w)
  have hu : AnalyticAt ℂ u z :=
    M.variety.analytic.analytic_transition e.val e.property a.val a.property z ⟨hz.1, ha⟩
  have hv : AnalyticAt ℂ v z := (coordinateEquiv M).toContinuousLinearMap.analyticAt (u z) |>.comp hu
  have ht : AnalyticAt ℂ t (v z) := by
    have hval : b.val (lineMap M x) = v z := in_chart M i x ha
    rw [← hval]
    apply (ProjectiveAnalyticSpace.manifold n).analytic_transition b.val b.property g.val g.property
    refine ⟨b.val.map_source hb, ?_⟩
    change b.val.symm (b.val (lineMap M x)) ∈ g.val.source
    rw [b.val.left_inv hb]
    exact hz.2
  apply (ht.comp hv).congr
  have hopen := e.val.isOpen_inter_preimage_symm a.val.open_source
  filter_upwards [hopen.mem_nhds ⟨hz.1, ha⟩] with w hw
  change g.val (affineInclusion i (coordinateEquiv M (a.val (e.val.symm w)))) =
    g.val (M.lines (e.val.symm w))
  exact congrArg g.val (lines_eq_affineInclusion M i _ hw.2).symm

/-- The original projective embedding, expressed in the line model with
the standard affine coordinates used for the Fubini–Study form. -/
def projectiveEmbeddingLineMap (X : ProjectiveVariety) :
    X.variety.analytic.space ⟶ (ProjectiveAnalyticSpace.manifold X.embedding.dimension).space :=
  X.embedding.map.analyticMap ≫ lineMap (standardProjectiveModel X.embedding.dimension)

theorem projectiveEmbeddingLineMap_immersion (X : ProjectiveVariety) :
    IsHolomorphicImmersion X.variety.analytic (ProjectiveAnalyticSpace.manifold X.embedding.dimension)
      (projectiveEmbeddingLineMap X) := by
  let M := standardProjectiveModel X.embedding.dimension
  let f : X.variety.analytic.space ⟶ M.variety.analytic.space := X.embedding.map.analyticMap
  have hf : IsHolomorphicImmersion X.variety.analytic M.variety.analytic f :=
    (closedImmersion_analytic X.embedding.map X.embedding.closed).2
  refine ⟨MixedHodge.HolomorphicMapComposition.comp _ _ _ f (lineMap M) hf.1
    (lineMap_holomorphic M), ?_⟩
  intro x
  obtain ⟨e, g, he, hg, hfg⟩ := hf.2 x
  obtain ⟨i, hi⟩ := chartSource_covers (M.lines (f x))
  let a := M.chart i
  let b := ProjectiveAnalyticSpace.chart i
  have ha : f x ∈ a.val.source := (M.chart_source i _).mpr hi
  have hb : projectiveEmbeddingLineMap X x ∈ b.val.source :=
    (ProjectiveAnalyticSpace.chart_source i).symm ▸ hi
  let φ : Coordinates X.variety.analytic → Coordinates M.variety.analytic :=
    fun w => a.val (f (e.val.symm w))
  have hinj : Function.Injective (fderiv ℂ φ (e.val x)) :=
    AnalyticImmersionCoordinates.change_target f hf.1 x e g a he hg ha hfg
  have hz : e.val x ∈ e.val.target ∩ e.val.symm ⁻¹' f ⁻¹' a.val.source := by
    refine ⟨e.val.map_source he, ?_⟩
    change f (e.val.symm (e.val x)) ∈ a.val.source
    rw [e.val.left_inv he]
    exact ha
  have hφ : AnalyticAt ℂ φ (e.val x) := hf.1 e a (e.val x) hz
  have hloc : (fun w => b.val (projectiveEmbeddingLineMap X (e.val.symm w))) =ᶠ[𝓝 (e.val x)]
      (fun w => coordinateEquiv M (φ w)) := by
    have hopen := e.val.isOpen_inter_preimage_symm (a.val.open_source.preimage f.hom.continuous)
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact in_chart M i (f (e.val.symm w)) hw.2
  refine ⟨e, b, he, hb, ?_⟩
  rw [hloc.fderiv_eq]
  change Function.Injective (fderiv ℂ ((coordinateEquiv M) ∘ φ) (e.val x))
  rw [fderiv_comp _ (coordinateEquiv M).differentiableAt hφ.differentiableAt]
  have hderiv : fderiv ℂ (coordinateEquiv M) (φ (e.val x)) =
      (coordinateEquiv M).toContinuousLinearMap := (coordinateEquiv M).toContinuousLinearMap.fderiv
  rw [hderiv]
  exact (coordinateEquiv M).injective.comp hinj

end CodexAIGC.ChosenProjectiveLineCoordinates

#print axioms CodexAIGC.ChosenProjectiveLineCoordinates.lineMap_holomorphic
#print axioms CodexAIGC.ChosenProjectiveLineCoordinates.projectiveEmbeddingLineMap_immersion
