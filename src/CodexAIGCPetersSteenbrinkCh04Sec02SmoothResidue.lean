import CodexAIGCPetersSteenbrinkCh04GysinFoundations
import CodexAIGCGenericSpectralSequence
import CodexAIGCNativeGodementSectionsFiltrationRealization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData ManifoldDifferentialForms

/-- Coefficients of a genuine smooth form in any analytic coordinate chart. -/
def smoothCoordinateValue (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)
    (a : SmoothForms X V p) (c : Chart X) (x : V)
    (v : Fin p → Coordinates X) : ℂ := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact a x (fun j => tangentCoordinateInverse X V x
    (fderiv ℝ (fun z => (selectedAtlasChart X x.val).val (c.val.symm z))
      (c.val x.val) (v j)))

abbrev SmoothWeightForm {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p m : ℕ) :=
  ↥(smoothWeightSubmodule D ⊤ p m)

/-- Literal left normal contraction of the smooth extension of
(z_1 ... z_m)*theta, tested on the dense clean stratum. -/
def SmoothResidueLaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) (q : ℕ)
    (r : SmoothWeightForm D (I.card+q) I.card →ₗ[ℂ]
      SmoothForms (intersectionModel D I).analytic ⊤ q) : Prop :=
  ∀ a (y : (intersectionModel D I).analytic.space),
    (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I →
    ∀ c : IntersectionAdaptedChart D I ((intersectionModel D I).underlying y),
    c.adapted.branches=I.card →
    ∀ (O : Opens X.space) (hy : (intersectionModel D I).map y ∈ O),
    (O : Set X.space) ⊆ c.adapted.chart.val.source →
    ∀ b : SmoothForms X O (I.card+q),
    (∀ (x : O) (hx : x.val ∈ D.openComplement) (v : Fin (I.card+q) → Coordinates X),
      smoothCoordinateValue X O (I.card+q) b c.adapted.chart x v =
        (∏ i : Fin I.card, c.adapted.chart.val x.val
          (Fin.castLE (le_trans c.enough c.adapted.branches_le) i)) *
        smoothCoordinateValue X (⊤ ⊓ D.openComplement) (I.card+q) a.val.val
          c.adapted.chart ⟨x.val, by exact ⟨by simp, hx⟩⟩ v) →
    ∀ (e : Chart (intersectionModel D I).analytic), y ∈ e.val.source →
    ∀ v : Fin q → Coordinates (intersectionModel D I).analytic,
      smoothCoordinateValue (intersectionModel D I).analytic ⊤ q (r a) e ⟨y, by simp⟩ v =
        smoothCoordinateValue X O (I.card+q) b c.adapted.chart
          ⟨(intersectionModel D I).map y, hy⟩
          (Fin.addCases
            (fun i : Fin I.card => Pi.single
              (Fin.castLE (le_trans c.enough c.adapted.branches_le) i) 1)
            (fun j : Fin q => fderiv ℂ
              (fun z => c.adapted.chart.val ((intersectionModel D I).map (e.val.symm z)))
                (e.val y) (v j)))

theorem exists_smoothResidue {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) (q : ℕ) :
    ∃! r : SmoothWeightForm D (I.card+q) I.card →ₗ[ℂ]
      SmoothForms (intersectionModel D I).analytic ⊤ q,
      SmoothResidueLaw D I q r := by sorry

def smoothResidue {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) (q : ℕ) :=
  Classical.choose (exists_smoothResidue D I q)

theorem exists_smoothResidueSum {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    ∃! r : SmoothWeightForm D (m+q) m →ₗ[ℂ]
      SmoothForms (multipleIntersectionModel D m).analytic ⊤ q,
      ∀ I : IntersectionIndex D m, ∀ a,
        smoothPullback (intersectionModel D I.val).analytic
          (multipleIntersectionModel D m).analytic (stratumCoproductInclusion D m I)
          (stratumCoproductInclusion_holomorphic D m I) q (r a) =
            smoothResidue D I.val q (by simpa only [I.property] using a) := by sorry

def smoothResidueSum {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :=
  Classical.choose (exists_smoothResidueSum D m q)

def smoothLogGlobalInt {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℂ)).obj (smoothLogGlobal D)

def smoothWeightTerm {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (n m : ℤ) : Submodule ℂ ((smoothLogGlobalInt D).X n) :=
  if hn : 0 ≤ n then
    (smoothWeightSubmodule D ⊤ n.toNat m).map
      (((smoothLogGlobal D).extendXIso ComplexShape.embeddingUpNat
        (show (n.toNat : ℤ)=n by omega)).inv.hom)
    else ⊥

theorem exists_smoothWeightFiltration {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (n : ℤ) :
    ∃ W : IncreasingFiltration ℂ ((smoothLogGlobalInt D).X n),
      ∀ m : ℤ, W.step m = smoothWeightTerm D n m := by sorry

def smoothWeightFiltration {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (n : ℤ) :=
  Classical.choose (exists_smoothWeightFiltration D n)

/-- This is an actual filtered complex of smooth global log forms, whose
E_1 is the holomorphic weight E_1 by Remark 4.4. -/
def smoothLogWeighted {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    WeightedCochainComplex ℂ where
  complex := smoothLogGlobalInt D
  weight := smoothWeightFiltration D
  weight_preserves := by sorry

def smoothWeightRepresentative {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ)
    (x : (smoothLogWeighted D).spectralCycles 1 m (m+q)) :
    SmoothWeightForm D (m+q) m := by
  refine ⟨((smoothLogGlobal D).extendXIso ComplexShape.embeddingUpNat rfl).hom.hom x.val, ?_⟩
  sorry

theorem smoothResidueSum_closed {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ)
    (x : (smoothLogWeighted D).spectralCycles 1 m (m+q)) :
    smoothD (multipleIntersectionModel D m).analytic ⊤ q
      (smoothResidueSum D m q (smoothWeightRepresentative D m q x)) = 0 := by sorry

/-- Every E_1 class is represented by a relative cycle. This law fixes the
comparison completely, including its (2*pi*i)^(-m) rational Tate normalization. -/
theorem exists_weightResidueEquiv {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    ∃! e : (smoothLogWeighted D).SpectralPage 1 m (m+q) ≃ₗ[ℂ]
      TwistedCohomology ℂ (multipleIntersectionModel D m).analytic.space q (-(m : ℤ)),
      ∀ x : (smoothLogWeighted D).spectralCycles 1 m (m+q),
        e (gradedClass ((smoothLogWeighted D).spectralCycles 1 m (m+q))
          ((smoothLogWeighted D).spectralBoundaries 1 m (m+q)) x) =
          (twistComplexRealization (multipleIntersectionModel D m).analytic.space q (-(m : ℤ))).symm
            (deRhamClass (multipleIntersectionModel D m).analytic q
              (smoothResidueSum D m q (smoothWeightRepresentative D m q x))
              (smoothResidueSum_closed D m q x)) := by sorry

def weightResidueEquiv {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :=
  Classical.choose (exists_weightResidueEquiv D m q)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
