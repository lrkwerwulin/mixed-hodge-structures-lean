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

theorem exists_projectiveSpaceModel (N : ℕ) : Nonempty (ProjectiveSpaceModel N) := by sorry

def standardProjectiveModel (N : ℕ) := Classical.choice (exists_projectiveSpaceModel N)
def standardProjectiveVariety (N : ℕ) := (standardProjectiveModel N).variety

theorem standardProjective_proper (N : ℕ) :
    AlgebraicGeometry.IsProper (standardProjectiveVariety N).toBase := by sorry

theorem standardProjective_compact (N : ℕ) :
    CompactSpace (standardProjectiveVariety N).analytic.space := by sorry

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
    AlgebraicGeometry.IsProper X.variety.toBase := by sorry

theorem projectiveVariety_compact (X : ProjectiveVariety) :
    CompactSpace X.variety.analytic.space := by sorry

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
    (P : ProjectiveMorphism f) : AlgebraicGeometry.IsProper f.algebraic := by sorry

structure SmoothProjectiveMorphism {X Y : SmoothVariety} (f : VarietyMorphism X Y) where
  projective : ProjectiveMorphism f
  smooth : AlgebraicGeometry.Smooth f.algebraic

theorem closedImmersion_analytic {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    (h : AlgebraicGeometry.IsClosedImmersion f.algebraic) :
    Topology.IsClosedEmbedding f.analyticMap ∧
      IsHolomorphicImmersion X.analytic Y.analytic f.analyticMap := by sorry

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
    closed := by sorry }

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
