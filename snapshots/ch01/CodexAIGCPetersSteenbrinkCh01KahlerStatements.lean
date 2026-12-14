import CodexAIGCVoisinCh06Original611MetricIndependenceDraftV1
import CodexAIGCVoisinCh06Original612ConjugationDraftV3
import CodexAIGCVoisinCh06Original617DdbarDraftV4
import CodexAIGCVoisinCh06Original618CanonicalDolbeaultDraftV1
import CodexAIGCVoisinCh06OriginalComplexHardLefschetzDraftV1

/-! Faithful geometric statement targets for Peters--Steenbrink 1.8--1.10
and 1.30. All cohomology groups are actual smooth de Rham quotients;
all types and operators are those of the original complex manifold.
These Prop definitions do not assert that their proofs are complete. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
open Module Set
open scoped Manifold ContDiff DirectSum
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
open CodexAIGC.Voisin Ch02 Ch03 Ch04 Ch05 Ch06
open Ch06.CanonicalPureDeRhamClasses Ch06.OriginalHarmonicTypeSpaces
open Ch06.Original611MetricIndependence Ch06.Original612Conjugation
open Ch06.Original617Ddbar Ch06.OriginalDeRhamLefschetzMap
open Ch06.GradedLefschetzAlgebra
open CodexAIGC.MixedHodge.ManifoldDifferentialForms

section Complex
variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ M]
local notation "I" => 𝓘(ℂ,Fin n → ℂ)
local notation "J" => realModelWithCorners I
local instance : IsManifold J ∞ M := complex_manifold_real_isManifold I
local notation "A" => fun k => SmoothComplexForm (M := M) J k
local notation "DR" => fun k => SmoothComplexDeRhamCohomology (M := M) J k

def formDegreeEquiv {a b : ℕ} (e : a=b) : A a ≃ₗ[ℂ] A b := by
  subst b
  exact LinearEquiv.refl ℂ _

def deRhamDegreeEquiv {a b : ℕ} (e : a=b) : DR a ≃ₗ[ℂ] DR b := by
  subst b
  exact LinearEquiv.refl ℂ _

/-- Actual pure-type subspace of the original smooth form space. -/
def pureForms (p q : ℕ) : Submodule ℂ (A (q+p)) :=
  LinearMap.range (geometricSmoothTypeProjection (M := M) I p q)

/-- Boundary of a pure (p,q-1)-form; it is zero at q=0. -/
def pureDbarBoundaries (p : ℕ) : (q : ℕ) → Submodule ℂ (A (q+p))
  | 0 => ⊥
  | q+1 => ((pureForms (n := n) (M := M) p q).map
      (geometricSmoothTotalDbar (M := M) I (q+p))).map
        (formDegreeEquiv (n := n) (M := M) (show (q+p)+1=(q+1)+p by omega)).toLinearMap

/-- Actual partial-dbar images of (p-1,q-1)-forms. Both zero-degree
edges have zero denominator rather than truncated nonzero primitives. -/
def pureDoubleBoundaries : (p q : ℕ) → Submodule ℂ (A (q+p))
  | 0, _ => ⊥
  | _+1, 0 => ⊥
  | p+1, q+1 => ((pureForms (n := n) (M := M) p q).map
      ((geometricSmoothTotalPartial (M := M) I ((q+p)+1)).comp
        (geometricSmoothTotalDbar (M := M) I (q+p)))).map
          (formDegreeEquiv (n := n) (M := M) (show (q+p)+1+1=(q+1)+(p+1) by omega)).toLinearMap

def bottChernBoundaries (p q : ℕ) :
    Submodule ℂ (originalPureClosedForms (M := M) I p q) :=
  (pureDoubleBoundaries (n := n) (M := M) p q).comap
    (originalPureClosedForms (M := M) I p q).subtype

/-- The actual Bott--Chern quotient; neither a formal label nor an
arbitrary vector space chosen to have the expected dimension. -/
abbrev BottChern (p q : ℕ) :=
  originalPureClosedForms (M := M) I p q ⧸ bottChernBoundaries (n := n) (M := M) p q

def hodgePiece (k : ℕ) (i : Fin (k+1)) : Submodule ℂ (DR k) :=
  (originalPureDeRhamSubspace (M := M) I (k-i.val) i.val).map
    (deRhamDegreeEquiv (n := n) (M := M) (show i.val+(k-i.val)=k by omega)).toLinearMap

variable [T2Space M] [CompactSpace M]
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
abbrev ComplexMetricData := HermitianMetric (realModelWithCorners 𝓘(ℂ,Fin n → ℂ))
  (complexAtlasAlmostComplexStructure (M := M) 𝓘(ℂ,Fin n → ℂ))

def isKahler (complexMetric : ComplexMetricData (n := n) (M := M)) : Prop := exteriorDerivative (M := M) J (complexMetric.kahlerForm J)=0

/-- The actual cohomology decomposition, its harmonic representative
description, and its actual conjugation symmetry. -/
def statement_1_8 (complexMetric : ComplexMetricData (n := n) (M := M)) (k : ℕ) : Prop :=
  isKahler (n := n) (M := M) complexMetric →
  DirectSum.IsInternal (hodgePiece (n := n) (M := M) k) ∧
  (∀ p q : ℕ,
    LinearMap.range (CanonicalPureDeRhamClasses.originalPureHarmonicToDeRham (M := M) I complexMetric p q) =
      originalPureDeRhamSubspace (M := M) I p q) ∧
  (∀ p q : ℕ,
    Set.image (fun c : DR (q+p) =>
      Ch06.OriginalClosedWedge.originalDeRhamDegreeCast (M := M) I (Nat.add_comm q p)
        (Ch06.DeRhamConjugation.originalDeRhamConjugation (M := M) J (q+p) c))
      (originalPureDeRhamSubspace (M := M) I p q : Set (DR (q+p))) =
        (originalPureDeRhamSubspace (M := M) I q p : Set (DR (p+q))))

/-- The four conditions of the original ddbar lemma, on an actual
closed pure form. Pure primitive spaces are explicit, including edges. -/
def statement_1_9 (complexMetric : ComplexMetricData (n := n) (M := M)) (p q : ℕ) (α : originalPureClosedForms (M := M) I p q) : Prop :=
  isKahler (n := n) (M := M) complexMetric →
  (α.val ∈ LinearMap.range (smoothComplexBoundaryMap (M := M) J (q+p)) ↔
    α.val ∈ pureDbarBoundaries (n := n) (M := M) p q) ∧
  (α.val ∈ pureDbarBoundaries (n := n) (M := M) p q ↔
    α.val ∈ pureDoubleBoundaries (n := n) (M := M) p q) ∧
  (α.val ∈ pureDoubleBoundaries (n := n) (M := M) p q ↔
    ∀ η : originalPureHarmonicSpace (M := M) I complexMetric p q,
      nativeHermitianComplexL2 (M := M) I complexMetric α.val η.val = 0)

/-- The natural Bott--Chern map is fixed by its value on every actual
closed pure representative, and its image is the metric-free Hodge piece. -/
def statement_1_10 (complexMetric : ComplexMetricData (n := n) (M := M)) (p q : ℕ) : Prop :=
  isKahler (n := n) (M := M) complexMetric →
  ∃ j : BottChern (n := n) (M := M) p q →ₗ[ℂ] DR (q+p),
    (∀ α : originalPureClosedForms (M := M) I p q,
      j ((bottChernBoundaries (n := n) (M := M) p q).mkQ α) =
        originalPureClosedToDeRham (M := M) I p q α) ∧
    Function.Injective j ∧
    LinearMap.range j = originalPureDeRhamSubspace (M := M) I p q ∧
    (∀ complexMetric' : HermitianMetric J (complexAtlasAlmostComplexStructure (M := M) I),
      isKahler (n := n) (M := M) complexMetric' →
      LinearMap.range (CanonicalPureDeRhamClasses.originalPureHarmonicToDeRham (M := M) I complexMetric' p q) =
        LinearMap.range j)

/-- The full two isomorphisms of Hard Lefschetz, with actual powers of
the actual Kahler wedge operator, together with all allowed injections. -/
def statement_1_30 (complexMetric : ComplexMetricData (n := n) (M := M)) : Prop :=
  ∀ hc : isKahler (n := n) (M := M) complexMetric,
    (∀ (k : ℕ) (hk : k≤n), Function.Bijective (originalDeRhamLefschetzPower (M := M) I complexMetric hc k hk)) ∧
    (∀ (p q : ℕ) (hpq : p+q≤n),
      ∃ e : originalPureDeRhamSubspace (M := M) I p q ≃ₗ[ℂ]
          originalPureDeRhamSubspace (M := M) I (n-q) (n-p),
        ∀ c, (e c : DR ((n-p)+(n-q))) =
          deRhamDegreeEquiv (n := n) (M := M) (show 2*n-(q+p)=(n-p)+(n-q) by omega)
            (originalDeRhamLefschetzPower (M := M) I complexMetric hc (q+p) (by omega) c)) ∧
    (∀ k r : ℕ, k≤n → r≤n-k →
      Function.Injective (raisingPower DR (originalDeRhamL (M := M) I complexMetric hc) r k))

/-- Reused genuine complex de Rham Hard Lefschetz isomorphism. -/
def theorem_1_30_deRham (complexMetric : ComplexMetricData (n := n) (M := M)) (hc : isKahler (n := n) (M := M) complexMetric) (k : ℕ) (hk : k≤n) :=
  Ch06.OriginalComplexHardLefschetz.originalComplexDeRhamHardLefschetzEquiv (M := M) I complexMetric hc k hk

/-- Reused actual conjugation map between the metric-free Hodge pieces. -/
def theorem_1_8_conjugation (p q : ℕ) := original_corollary_6_12 (M := M) I p q

end Complex
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
