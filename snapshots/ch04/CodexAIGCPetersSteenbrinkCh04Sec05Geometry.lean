import CodexAIGCClosedImmersionDerivative
import CodexAIGCAnalyticClosedEmbedding
import CodexAIGCProjectiveSchemeProperMap
import CodexAIGCProjectiveLineCompact
import CodexAIGCProjectiveSmoothVariety
import CodexAIGCSNCComplementDense
import CodexAIGCPetersSteenbrinkCh04Sec04Statements
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CodexAIGCHolomorphicMapComposition

/-! Actual projective schemes, projective coordinate models, projective
embeddings/maps, smooth compactifications and hyperplane sections.
These structures contain geometric data, not cohomological conclusions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def projectiveScheme (N : ℕ) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (N+1)) ℂ)

abbrev ProjectivePoint (N : ℕ) :=
  {L : Submodule ℂ (Fin (N+1) → ℂ) // Module.finrank ℂ L=1}

/-- A concrete analytic realization of the actual Proj scheme.
The coordinate charts are the usual ratios v_j/v_i on one-dimensional lines. -/
structure ProjectiveSpaceModel (N : ℕ) where
  variety : SmoothVariety
  schemeIso : variety.scheme ≅ projectiveScheme N
  dimension : variety.analytic.dimension=N
  lines : variety.analytic.space ≃ ProjectivePoint N
  chart : Fin (N+1) → Chart variety.analytic
  chart_source : ∀ i x, x ∈ (chart i).val.source ↔
    ∃ v ∈ (lines x).val, v i ≠ 0
  chart_coordinates : ∀ i x, x ∈ (chart i).val.source →
    ∀ v ∈ (lines x).val, v i ≠ 0 → ∀ j : Fin N,
      (chart i).val x (Fin.cast dimension.symm j) = v (i.succAbove j) / v i

theorem exists_projectiveSpaceModel (N : ℕ) : Nonempty (ProjectiveSpaceModel N) := by
  refine ⟨{
    variety := CodexAIGC.ProjectiveSmoothVariety.variety N
    schemeIso := Iso.refl _
    dimension := rfl
    lines := Equiv.refl (ProjectivePoint N)
    chart := CodexAIGC.ProjectiveAnalyticSpace.chart
    chart_source := ?_
    chart_coordinates := ?_
  }⟩
  · intro i x
    change x ∈ (CodexAIGC.ProjectiveAnalyticSpace.chart i).val.source ↔
      x ∈ CodexAIGC.ProjectiveLineCoordinates.chartSource i
    rw [CodexAIGC.ProjectiveAnalyticSpace.chart_source]
  · intro i x hx v hv hi j
    exact CodexAIGC.ProjectiveAnalyticSpace.chart_coordinates i x hx hv hi j

def standardProjectiveModel (N : ℕ) := Classical.choice (exists_projectiveSpaceModel N)
def standardProjectiveVariety (N : ℕ) := (standardProjectiveModel N).variety

theorem standardProjective_proper (N : ℕ) :
    AlgebraicGeometry.IsProper (standardProjectiveVariety N).toBase := by
  let M := standardProjectiveModel N
  let f : CodexAIGC.ProjectiveSchemePoints.polynomialProj N ⟶ complexBase :=
    M.schemeIso.inv ≫ M.variety.toBase
  letI : AlgebraicGeometry.LocallyOfFiniteType M.variety.toBase := M.variety.finiteType
  have hf : AlgebraicGeometry.LocallyOfFiniteType f := by
    dsimp only [f]
    infer_instance
  letI : AlgebraicGeometry.IsProper f := CodexAIGC.ProjectiveSchemePoints.isProper_of_locallyOfFiniteType f hf
  have h : M.schemeIso.hom ≫ f = M.variety.toBase := by
    dsimp only [f]
    rw [Iso.hom_inv_id_assoc]
  change AlgebraicGeometry.IsProper M.variety.toBase
  rw [← h]
  infer_instance

namespace CodexProjectiveCompact73

open CodexAIGC.ProjectiveLineCoordinates
open scoped CodexAIGC.ProjectiveLineCoordinates

variable {N : ℕ}

private theorem continuousOn_lines_symm (M : ProjectiveSpaceModel N) (i : Fin (N+1)) :
    ContinuousOn M.lines.symm (chartSource i) := by
  let e := (M.chart i).val
  let a := fun L : Domain (K := ℂ) i => fun j : Fin M.variety.analytic.dimension =>
    coordinates i L (Fin.cast M.dimension j)
  have ha : Continuous a := by
    apply continuous_pi
    intro j
    exact (continuous_apply (Fin.cast M.dimension j)).comp (continuous_coordinates i)
  have hs (L : Domain (K := ℂ) i) : M.lines.symm L.val ∈ e.source := by
    apply (M.chart_source i _).2
    rw [M.lines.apply_symm_apply]
    exact L.property
  have hval (L : Domain (K := ℂ) i) : e (M.lines.symm L.val) = a L := by
    obtain ⟨v, hv, hi⟩ := L.property
    have hv' : v ∈ (M.lines (M.lines.symm L.val)).val := by
      rwa [M.lines.apply_symm_apply]
    funext j
    have h := M.chart_coordinates i (M.lines.symm L.val) (hs L) v hv' hi (Fin.cast M.dimension j)
    simpa [e, a, coordinates_ratio i L hv hi] using h
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun L : Domain (K := ℂ) i => M.lines.symm L.val)
  have hc : Continuous (fun L : Domain (K := ℂ) i => e.symm (a L)) :=
    continuousOn_univ.1 (e.continuousOn_symm.comp ha.continuousOn (fun L _ => by
      rw [← hval L]
      exact e.map_source (hs L)))
  have h : (fun L : Domain (K := ℂ) i => e.symm (a L)) =
      (fun L : Domain (K := ℂ) i => M.lines.symm L.val) := by
    funext L
    rw [← hval L, e.left_inv (hs L)]
  rw [h] at hc
  exact hc

private theorem compact (M : ProjectiveSpaceModel N) : CompactSpace M.variety.analytic.space := by
  have h : Continuous M.lines.symm := by
    apply continuous_iff_continuousAt.2
    intro L
    obtain ⟨i, hi⟩ := chartSource_covers L
    exact ((continuousOn_lines_symm M i) L hi).continuousAt ((isOpen_chartSource i).mem_nhds hi)
  letI : CompactSpace (Line ℂ N) := compactSpace_line
  constructor
  rw [← Set.range_eq_univ.mpr M.lines.symm.surjective]
  exact isCompact_range h

end CodexProjectiveCompact73

theorem standardProjective_compact (N : ℕ) :
    CompactSpace (standardProjectiveVariety N).analytic.space :=
  CodexProjectiveCompact73.compact (standardProjectiveModel N)

def VarietyMorphism.identity (X : SmoothVariety) : VarietyMorphism X X where
  algebraic := 𝟙 _
  over := by simp
  analyticMap := 𝟙 _
  point_compatibility := by simp
  holomorphic := by
    intro e he g hg
    exact X.analytic.analytic_transition e he g hg

def VarietyMorphism.compose {X Y Z : SmoothVariety}
    (f : VarietyMorphism X Y) (g : VarietyMorphism Y Z) : VarietyMorphism X Z where
  algebraic := f.algebraic ≫ g.algebraic
  over := by rw [Category.assoc,g.over,f.over]
  analyticMap := f.analyticMap ≫ g.analyticMap
  point_compatibility := by
    intro x
    change (Z.points (g.analyticMap (f.analyticMap x))).val =
      (X.points x).val ≫ (f.algebraic ≫ g.algebraic)
    rw [g.point_compatibility, f.point_compatibility, Category.assoc]
  holomorphic := by
    intro e he k hk
    exact HolomorphicMapComposition.comp X.analytic Y.analytic Z.analytic
      f.analyticMap g.analyticMap
      (fun a b => f.holomorphic a.val a.property b.val b.property)
      (fun a b => g.holomorphic a.val a.property b.val b.property) ⟨e,he⟩ ⟨k,hk⟩

theorem varietyMorphism_holomorphic {X Y : SmoothVariety} (f : VarietyMorphism X Y) :
    IsHolomorphicMap X.analytic Y.analytic f.analyticMap := by
  intro e g
  exact f.holomorphic e.val e.property g.val g.property

structure ProjectiveEmbedding (X : SmoothVariety) where
  dimension : ℕ
  map : VarietyMorphism X (standardProjectiveVariety dimension)
  closed : AlgebraicGeometry.IsClosedImmersion map.algebraic

structure ProjectiveVariety where
  variety : SmoothVariety
  embedding : ProjectiveEmbedding variety

theorem projectiveVariety_proper (X : ProjectiveVariety) :
    AlgebraicGeometry.IsProper X.variety.toBase := by
  letI : AlgebraicGeometry.IsClosedImmersion X.embedding.map.algebraic := X.embedding.closed
  letI : AlgebraicGeometry.IsProper (standardProjectiveVariety X.embedding.dimension).toBase :=
    standardProjective_proper X.embedding.dimension
  rw [← X.embedding.map.over]
  infer_instance

theorem projectiveVariety_compact (X : ProjectiveVariety) :
    CompactSpace X.variety.analytic.space := by
  let f := X.embedding.map
  letI : AlgebraicGeometry.IsClosedImmersion f.algebraic := X.embedding.closed
  letI : CompactSpace (standardProjectiveVariety X.embedding.dimension).analytic.space :=
    standardProjective_compact X.embedding.dimension
  have h := AnalyticClosedRange.isClosedEmbedding f
  refine ⟨h.isEmbedding.isCompact_iff.2 ?_⟩
  rw [Set.image_univ]
  exact h.isClosed_range.isCompact

/-- No normal-crossing condition is imposed here (Remark 4.21, Corollary 4.22). -/
structure SmoothCompactification (U : SmoothVariety) where
  ambient : SmoothVariety
  proper : AlgebraicGeometry.IsProper ambient.toBase
  compact : CompactSpace ambient.analytic.space
  inclusion : VarietyMorphism U ambient
  openImmersion : AlgebraicGeometry.IsOpenImmersion inclusion.algebraic
  dense : DenseRange inclusion.analyticMap

def goodToSmoothCompactification {U : SmoothVariety} (C : GoodCompactification U) :
    SmoothCompactification U where
  ambient := C.ambient
  proper := C.proper
  compact := C.compact
  inclusion := C.openEmbedding
  openImmersion := C.algebraicOpenImmersion
  dense := by exact CodexAIGC.SNCComplementDense.compactification C

/-- For smooth complex varieties this is equivalent to quasi-projectivity:
an open embedding in a smooth projective compactification (by resolution).
It contains no cohomological fixed-part assumption. -/
structure QuasiProjectiveSmooth (U : SmoothVariety) where
  compactification : SmoothCompactification U
  projective : ProjectiveEmbedding compactification.ambient

/-- Genuine relative projectivity: a closed immersion into P^N x_base Y. -/
structure ProjectiveMorphism {X Y : SmoothVariety} (f : VarietyMorphism X Y) where
  dimension : ℕ
  embedding : X.scheme ⟶ pullback (standardProjectiveVariety dimension).toBase Y.toBase
  closed : AlgebraicGeometry.IsClosedImmersion embedding
  over : embedding ≫ pullback.snd (standardProjectiveVariety dimension).toBase Y.toBase =
    f.algebraic

theorem projectiveMorphism_proper {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    (P : ProjectiveMorphism f) : AlgebraicGeometry.IsProper f.algebraic := by
  letI : AlgebraicGeometry.IsClosedImmersion P.embedding := P.closed
  letI : AlgebraicGeometry.IsProper (standardProjectiveVariety P.dimension).toBase :=
    standardProjective_proper P.dimension
  rw [← P.over]
  infer_instance

structure SmoothProjectiveMorphism {X Y : SmoothVariety} (f : VarietyMorphism X Y) where
  projective : ProjectiveMorphism f
  smooth : AlgebraicGeometry.Smooth f.algebraic

theorem closedImmersion_analytic {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    (h : AlgebraicGeometry.IsClosedImmersion f.algebraic) :
    Topology.IsClosedEmbedding f.analyticMap ∧
      IsHolomorphicImmersion X.analytic Y.analytic f.analyticMap := by
  letI : AlgebraicGeometry.IsClosedImmersion f.algebraic := h
  exact CodexAIGC.AffineAnalyticPoints.closedImmersion_analytic_native f

/-- Smooth hyperplane section in an actual projective embedding.
The vanishing locus of a linear form is expressed invariantly on lines. -/
structure HyperplaneSection (X : ProjectiveVariety) where
  variety : SmoothVariety
  inclusion : VarietyMorphism variety X.variety
  closed : AlgebraicGeometry.IsClosedImmersion inclusion.algebraic
  embedding : ProjectiveEmbedding X.variety
  equation : (Fin (embedding.dimension+1) → ℂ) →ₗ[ℂ] ℂ
  nonzero : equation ≠ 0
  locus : ∀ x : X.variety.analytic.space,
    (∃ y, inclusion.analyticMap y=x) ↔
      ((standardProjectiveModel embedding.dimension).lines
        (embedding.map.analyticMap x)).val ≤ LinearMap.ker equation
  codimension : variety.analytic.dimension+1=X.variety.analytic.dimension ∨
    IsEmpty variety.analytic.space

def hyperplaneProjective {X : ProjectiveVariety} (Y : HyperplaneSection X) :
    ProjectiveVariety where
  variety := Y.variety
  embedding := {
    dimension := X.embedding.dimension
    map := Y.inclusion.compose X.embedding.map
    closed := by
      letI : AlgebraicGeometry.IsClosedImmersion Y.inclusion.algebraic := Y.closed
      letI : AlgebraicGeometry.IsClosedImmersion X.embedding.map.algebraic := X.embedding.closed
      change AlgebraicGeometry.IsClosedImmersion (Y.inclusion.algebraic ≫ X.embedding.map.algebraic)
      infer_instance }

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
