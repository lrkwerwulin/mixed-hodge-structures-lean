import CodexAIGCVoisinCh05OriginalBundleCanonicalFiniteCohomology
import CodexAIGCVoisinCh05SerreDerivedIntegralPairing

/-! Actual vector-bundle Hodge and Serre interfaces. The p-form bundle
below has the original tangent fibres and original E-valued alternating
maps. The induced-metric dictionary for Peters--Steenbrink's specified
TX/E metrics, and the wedge identification of K tensor (Omega^p E)^dual
with Omega^(n-p)(E^dual), remain separately recorded obligations. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
open Module Bundle
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
open CodexAIGC.Voisin Ch02 Ch03 Ch04 Ch05

variable {n : ℕ} {H M F : Type} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℂ (Fin n → ℂ) H)
  [I.Boundaryless] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type} [∀ x,AddCommGroup (V x)] [∀ x,Module ℂ (V x)]
  [∀ x,TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  [T2Space M] [CompactSpace M]
local instance : IsManifold (realModelWithCorners I) ∞ M := complex_manifold_real_isManifold I
local instance : ∀ x, Module ℝ (V x) := complexBundleRealModule V
local instance : ∀ x, IsScalarTower ℝ ℂ (V x) := complexBundleRealScalarTower V
local instance (p : ℕ) : FiniteDimensional ℂ ((Fin n → ℂ) [⋀^Fin p]→L[ℂ] F) :=
  coordinateBundleAntiform_finiteDimensional p
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- Finite dimension, genuine three-term direct sum, orthogonal harmonic
projection, and the natural quotient-to-harmonic isomorphism for E-valued
(0,q)-forms. Neither the decomposition nor bijectivity is an input field. -/
def statement_1_3_bundle
    (hX : HermitianMetric (realModelWithCorners I) (complexAtlasAlmostComplexStructure (M := M) I))
    (hE : HolomorphicHermitianBundleMetric (F := F) (V := V) I) (q : ℕ) : Prop :=
  letI : ∀ y, IsTopologicalAddGroup (V y) := bundleFiber_topologicalAddGroup (F := F)
  letI : ∀ y, ContinuousSMul ℂ (V y) := bundleFiber_continuousSMul (F := F)
  FiniteDimensional ℂ (originalBundleHarmonicForms I hX hE q) ∧
  ∃ S : (originalBundleHarmonicForms I hX hE q ×
      (LinearMap.range (originalBundleBoundaryMap (F := F) (V := V) I q) ×
        LinearMap.range (originalBundleCodifferentialAllDegrees I hX hE q))) ≃ₗ[ℂ]
      SmoothBundleAntiform (F := F) (V := V) I q,
    (∀ a b c, S (a,b,c)=a.val+b.val+c.val) ∧
    (∀ α : SmoothBundleAntiform (F := F) (V := V) I q,
      ∀ η : originalBundleHarmonicForms I hX hE q,
        (originalBundleL2PositiveMetric I hX hE q).form.sesq
          (α-(S.symm α).1.val) η.val=0) ∧
    ∃ e : BundleDolbeaultCohomology (F := F) (V := V) I q ≃ₗ[ℂ]
        originalBundleHarmonicForms I hX hE q,
      ∀ α : bundleDolbeaultClosedForms (F := F) (V := V) I q,
        e (bundleDolbeaultClass I q α)=(S.symm α.val).1

abbrev HolomorphicPFormModel (p : ℕ) := (Fin n → ℂ) [⋀^Fin p]→L[ℂ] F
abbrev HolomorphicPFormFiber (p : ℕ) (x : M) := TangentSpace I x [⋀^Fin p]→L[ℂ] V x

/-- The same complete analytic statement on the actual Omega^p(E)
bundle. The metric supplied here is on that bundle; the precise induced
metric from the book's TX/E inputs is still a tracked specialization. -/
def statement_1_3_p_forms
    (hX : HermitianMetric (realModelWithCorners I) (complexAtlasAlmostComplexStructure (M := M) I))
    (p q : ℕ) : Prop :=
  letI : ∀ y, IsTopologicalAddGroup (V y) := bundleFiber_topologicalAddGroup (F := F)
  letI : ∀ y, ContinuousSMul ℂ (V y) := bundleFiber_continuousSMul (F := F)
  ∀ hPE : HolomorphicHermitianBundleMetric (F := HolomorphicPFormModel (n := n) (F := F) p)
      (V := HolomorphicPFormFiber (V := V) I p) I,
  statement_1_3_bundle (F := HolomorphicPFormModel (n := n) (F := F) p)
    (V := HolomorphicPFormFiber (V := V) I p) I hX hPE q

/-- Natural derived Serre duality for the original arbitrary bundle,
fixed on all closed representatives by its actual integral pairing. -/
def statement_1_4_bundle
    (hX : HermitianMetric (realModelWithCorners I) (complexAtlasAlmostComplexStructure (M := M) I))
    (_hE : HolomorphicHermitianBundleMetric (F := F) (V := V) I) (q : ℕ) (hq : q≤n) : Prop :=
  letI : ∀ y, IsTopologicalAddGroup (V y) := bundleFiber_topologicalAddGroup (F := F)
  letI : ∀ y, ContinuousSMul ℂ (V y) := bundleFiber_continuousSMul (F := F)
  letI := holomorphicSectionCohomologyModule (F := F) (V := V) I q
  letI := holomorphicSectionCohomologyModule (F := CanonicalDualModel n F)
    (V := CanonicalDualFiber (V := V) I) I (n-q)
  ∃ e : ((sheafCohomology (TopCat.of M) q).obj
      (holomorphicSectionAbelianSheaf (F := F) (V := V) I)) ≃ₗ[ℂ]
      Module.Dual ℂ ((sheafCohomology (TopCat.of M) (n-q)).obj
        (holomorphicSectionAbelianSheaf (F := CanonicalDualModel n F)
          (V := CanonicalDualFiber (V := V) I) I)),
    ∀ (α : bundleDolbeaultClosedForms (F := F) (V := V) I q)
      (β : bundleDolbeaultClosedForms (F := CanonicalDualModel n F)
        (V := CanonicalDualFiber (V := V) I) I (n-q)),
      e (bundleDolbeaultDerivedClosedClass I q α) (bundleDolbeaultDerivedClosedClass I (n-q) β)=
        originalBundleSerreIntegral I hX hq α.val β.val

/-- Existing Voisin proof reused without adding a new analytic axiom.
Its transitive assumptions are audited separately from statement coverage. -/
theorem theorem_1_4_bundle
    (hX : HermitianMetric (realModelWithCorners I) (complexAtlasAlmostComplexStructure (M := M) I))
    (hE : HolomorphicHermitianBundleMetric (F := F) (V := V) I) (q : ℕ) (hq : q≤n) :
    statement_1_4_bundle (F := F) (V := V) I hX hE q hq := by
  letI : ∀ y, IsTopologicalAddGroup (V y) := bundleFiber_topologicalAddGroup (F := F)
  letI : ∀ y, ContinuousSMul ℂ (V y) := bundleFiber_continuousSMul (F := F)
  exact ⟨originalBundleSerreDerivedEquiv I hX hE hq,
    originalBundleSerreDerivedEquiv_classes I hX hE hq⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
