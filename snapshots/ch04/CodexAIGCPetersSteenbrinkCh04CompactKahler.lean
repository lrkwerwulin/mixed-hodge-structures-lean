import CodexAIGCChartImmersionDerivative
import CodexAIGCFubiniStudyHolomorphicPullback
import CodexAIGCFubiniStudyProjectiveAtlas
import CodexAIGCProjectiveEmbeddingLineImmersion
import CodexAIGCCompactRationalComplementFinite
import CodexAIGCAnalyticLogCoefficientComparison
import CodexAIGCPetersSteenbrinkCh04Sec03Functoriality
import CodexAIGCHypercohomologyWeight
import CodexAIGCPetersSteenbrinkCh04Sec05Invariance

/-! Compact Kahler extension of IV.1--IV.3.
A Kahler form is a closed positive real (1,1)-form, expressed in the
existing analytic coordinates. No algebraic model is required.
The purity and MHC conditions below are conclusions, with pending proofs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct ContDiff
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients Comparison

/-- Coordinate presentation of a genuine Kahler form.
J is multiplication by i on the real tangent space. Positivity is
omega(v,Jv)>0; J-invariance is the real (1,1) condition. -/
structure KahlerForm (X : AnalyticManifold) where
  form : Chart X → Coordinates X → (Coordinates X [⋀^Fin 2]→L[ℝ] ℝ)
  zero_outside : ∀ e z, z ∉ e.val.target → form e z = 0
  smooth : ∀ e, ContDiffOn ℝ ∞ (form e) e.val.target
  compatible : ∀ e f (x : X.space), x ∈ e.val.source → x ∈ f.val.source →
    ∀ v : Fin 2 → Coordinates X,
      form e (e.val x) v =
        form f (f.val x) (fun j =>
          fderiv ℝ (fun z => f.val (e.val.symm z)) (e.val x) (v j))
  type_one_one : ∀ e z, z ∈ e.val.target → ∀ v w : Coordinates X,
    form e z ![Complex.I • v, Complex.I • w] = form e z ![v,w]
  positive : ∀ e z, z ∈ e.val.target → ∀ v : Coordinates X, v ≠ 0 →
    0 < form e z ![v, Complex.I • v]
  closed : ∀ e z, z ∈ e.val.target → extDeriv (form e) z = 0

/-- Geometry only: compactness, a Kahler form, and an SNC divisor. -/
structure CompactKahlerLogPair where
  ambient : AnalyticManifold
  compact : CompactSpace ambient.space
  kahler : KahlerForm ambient
  divisor : SimpleNormalCrossingDivisor ambient

/-- The same actual graded log complex and Tate lattice as Lemma 4.9(3). -/
def kahlerGradedHodgeComplex (C : CompactKahlerLogPair) (m : ℕ) :
    NativeGeneralSheafHodgeComplex IntegerCoefficients C.ambient.space m where
  source := integralResiduePlus C.divisor m
  native := (logBifiltered C.divisor).gradedSingleFilteredSheafComplex m
  comparison := tateGradedComparison C.divisor m
  comparison_sheaf_iso := by sorry
  comparison_induced_structure := by sorry
  cohomology_finite := by sorry
  differential_strict := by sorry
  cohomology_pure := by sorry

/-- Proposition 4.11 for compact Kahler pairs, in the existing native category.
The underlying comparison is the same Godement/de Rham zigzag, including
the integral source and the unshifted canonical rational filtration. -/
def kahlerHodgeDeRhamSheafMHC (C : CompactKahlerLogPair) :
    NativeGeneralSheafMixedHodgeComplex IntegerCoefficients C.ambient.space where
  source := godementDirectImagePlus IntegerCoefficients C.divisor
  rationalized := canonicalFiltered (godementDirectImagePlus RationalCoefficients C.divisor)
  native := logBifiltered C.divisor
  firstComparison := .direct ⟨godementCoefficient C.divisor
    (algebraMap IntegerCoefficients RationalCoefficients)⟩
  firstComparison_sheaf_iso := by sorry
  secondComparison := hodgeDeRhamBeta C.divisor (algebraMap RationalCoefficients ℂ)
  secondComparison_graded_sheaf_iso := by sorry
  graded_comparison_induced_structure := by sorry
  graded_cohomology_finite := by sorry
  graded_differential_strict := by sorry
  graded_cohomology_pure := by sorry
  cohomology_finite := by sorry

abbrev KahlerRationalHypercohomology (C : CompactKahlerLogPair) (k : ℤ) :=
  hypercohomology ℚ C.ambient.space (godementDirectImagePlus ℚ C.divisor) k

instance kahlerRationalHypercohomologyFinite (C : CompactKahlerLogPair) (k : ℤ) :
    FiniteDimensional ℚ (KahlerRationalHypercohomology C k) := by
  letI := C.compact
  letI := CompactRationalComplementFinite.ordinary C.divisor k
  exact Module.Finite.equiv (godementOpenCohomologyIso ℚ C.divisor k).symm.toLinearEquiv

instance kahlerComplementCohomologyFinite (C : CompactKahlerLogPair) (k : ℤ) :
    FiniteDimensional ℚ
      (ordinaryCohomology ℚ (TopCat.of C.divisor.openComplement) k) := by
  letI := C.compact
  exact CompactRationalComplementFinite.ordinary C.divisor k

theorem kahlerRationalLogMate_isIso (C : CompactKahlerLogPair) (k : ℤ) :
    IsIso (sourceLinearSheafHypercohomologyMate C.ambient.space (algebraMap ℚ ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ))
      (hodgeDeRhamBetaUnderlying C.divisor (algebraMap ℚ ℂ)) k) := by
  exact AnalyticLogCoefficientComparison.of_finite C.divisor k
    (kahlerComplementCohomologyFinite C k)

/-- Scalar comparison normalized by the actual comparison pseudomorphism. -/
def kahlerRationalLogComparison (C : CompactKahlerLogPair) (k : ℤ) :
    ℂ ⊗[ℚ] (KahlerRationalHypercohomology C k) ≃ₗ[ℂ]
      hypercohomology ℂ C.ambient.space (logarithmicPlus C.divisor) k := by
  letI := kahlerRationalLogMate_isIso C k
  exact (NativeScalarExtension.tensorEquiv (S := ℂ)
    (KahlerRationalHypercohomology C k)).symm.trans
      (asIso (sourceLinearSheafHypercohomologyMate C.ambient.space (algebraMap ℚ ℂ)
        (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ))
        (hodgeDeRhamBetaUnderlying C.divisor (algebraMap ℚ ℂ)) k)).toLinearEquiv

/-- The shift m-k belongs to the cohomological weight, not to F. -/
def kahlerRationalWeightStep (C : CompactKahlerLogPair) (k m : ℤ) :
    Submodule ℚ (KahlerRationalHypercohomology C k) :=
  hypercohomologyImage (godementDirectImagePlus ℚ C.divisor)
    ((canonicalWeight (godementDirectImageConstant ℚ C.divisor)).step (m-k)) k

theorem exists_kahlerRationalWeight (C : CompactKahlerLogPair) (k : ℤ) :
    ∃ W : IncreasingFiltration ℚ (KahlerRationalHypercohomology C k),
      ∀ m, W.step m = kahlerRationalWeightStep C k m := by
  let B := godementDirectImagePlus ℚ C.divisor
  let W := CodexAIGC.HypercohomologyWeight.weight B
    (canonicalWeight (godementDirectImageConstant ℚ C.divisor)) k
  refine ⟨W.shift (-k),?_⟩
  intro m
  exact CodexAIGC.HypercohomologyWeight.weight_step B
    (canonicalWeight (godementDirectImageConstant ℚ C.divisor)) k (m-k)

def kahlerRationalWeight (C : CompactKahlerLogPair) (k : ℤ) :=
  Classical.choose (exists_kahlerRationalWeight C k)

def kahlerCanonicalHyperMHS (C : CompactKahlerLogPair) (k : ℤ) :
    FieldMixedHodgeStructure ℚ (KahlerRationalHypercohomology C k) where
  weight := kahlerRationalWeight C k
  hodge := ((logSingleFiltered C.divisor).hypercohomologyHodge k).comap
    (kahlerRationalLogComparison C k).toLinearMap
    (kahlerRationalLogComparison C k).injective
  graded_pure := by sorry

/-- Transport to the genuine cohomology of the complement by augmentation. -/
def kahlerCohomologyMHS (C : CompactKahlerLogPair) (k : ℤ) :
    FieldMixedHodgeStructure ℚ
      (ordinaryCohomology ℚ (TopCat.of C.divisor.openComplement) k) :=
  transportMixedHodgeQ (kahlerCanonicalHyperMHS C k)
    (godementOpenCohomologyIso ℚ C.divisor k).toLinearEquiv

theorem kahler_complex_weight_formula (C : CompactKahlerLogPair) (k m : ℤ) :
    LinearMap.range ((kahlerRationalLogComparison C k).toLinearMap.comp
      ((kahlerRationalWeightStep C k m).subtype.baseChange ℂ)) =
        logCohomologyWeight C.divisor k m := by sorry

theorem kahler_hodge_formula (C : CompactKahlerLogPair) (k p : ℤ) :
    ((kahlerCanonicalHyperMHS C k).hodge.step p).map
      (kahlerRationalLogComparison C k).toLinearMap =
        logCohomologyHodge C.divisor k p := by
  change ((((logSingleFiltered C.divisor).hypercohomologyHodge k).step p).comap
    (kahlerRationalLogComparison C k).toLinearMap).map
      (kahlerRationalLogComparison C k).toLinearMap = _
  rw [Submodule.map_comap_eq_of_surjective (kahlerRationalLogComparison C k).surjective]
  rfl

/-- No claim that every smooth proper algebraic variety is Kahler is made.
When a Kahler form is supplied on the SAME ambient manifold, both factories
produce exactly the same native MHC, not merely isomorphic new objects. -/
theorem kahlerMHC_agrees_algebraic {U : SmoothVariety}
    (C : GoodCompactification U) (w : KahlerForm C.ambient.analytic) :
    kahlerHodgeDeRhamSheafMHC
      ⟨C.ambient.analytic,C.compact,w,C.divisor.analytic⟩ =
        hodgeDeRhamSheafMHC C := by rfl

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

open Filter Set Topology
open scoped CodexAIGC.ProjectiveLineCoordinates

namespace CodexAIGC.ProjectiveKahlerPullback

open MixedHodge.PetersSteenbrink.Ch04 ProjectiveAnalyticSpace ProjectiveLineCoordinates
open FubiniStudyHolomorphicPullback Voisin.Ch03

variable {X : AnalyticManifold} {n : ℕ}
  (f : X.space ⟶ (ProjectiveAnalyticSpace.manifold n).space)

private def coordinates (e : Chart X) (i : Fin (n + 1)) (z : Coordinates X) : Fin n → ℂ :=
  rawChart i (f (e.val.symm z))

private abbrev domain (e : Chart X) (i : Fin (n + 1)) : Set (Coordinates X) :=
  e.val.target ∩ e.val.symm ⁻¹' f ⁻¹' (rawChart i).source

private theorem domain_open (e : Chart X) (i : Fin (n + 1)) : IsOpen (domain f e i) :=
  e.val.isOpen_inter_preimage_symm ((rawChart i).open_source.preimage f.hom.continuous)

private theorem covers (e : Chart X) (z : Coordinates X) (hz : z ∈ e.val.target) :
    ∃ i, z ∈ domain f e i := by
  obtain ⟨i, hi⟩ := chartSource_covers (f (e.val.symm z))
  exact ⟨i, hz, (rawChart_source i).symm ▸ hi⟩

private theorem coordinate_analytic
    (hf : IsHolomorphicMap X (ProjectiveAnalyticSpace.manifold n) f)
    (e : Chart X) (i : Fin (n + 1)) (z : Coordinates X) (hz : z ∈ domain f e i) :
    AnalyticAt ℂ (coordinates f e i) z :=
  hf e (ProjectiveAnalyticSpace.chart i) z hz

/-- Pullbacks computed using different projective charts agree on the overlap. -/
private theorem overlap (hf : IsHolomorphicMap X (ProjectiveAnalyticSpace.manifold n) f)
    (e : Chart X) (i j : Fin (n + 1)) {z : Coordinates X}
    (hi : z ∈ domain f e i) (hj : z ∈ domain f e j) :
    form (coordinates f e i) z = form (coordinates f e j) z := by
  let a := coordinates f e i
  let b := coordinates f e j
  let t : (Fin n → ℂ) → Fin n → ℂ := fun w => rawChart j ((rawChart i).symm w)
  have hl : b =ᶠ[𝓝 z] t ∘ a := by
    filter_upwards [(domain_open f e i).mem_nhds hi] with w hw
    change rawChart j (f (e.val.symm w)) =
      rawChart j ((rawChart i).symm (rawChart i (f (e.val.symm w))))
    rw [(rawChart i).left_inv hw.2]
  have ht : a z ∈ (rawChart i).target ∩ (rawChart i).symm ⁻¹' (rawChart j).source := by
    refine ⟨(rawChart i).map_source hi.2, ?_⟩
    change (rawChart i).symm (rawChart i (f (e.val.symm z))) ∈ (rawChart j).source
    rw [(rawChart i).left_inv hi.2]
    exact hj.2
  have hta : AnalyticAt ℝ t (a z) := (rawTransition i j _ ht).restrictScalars
  have ha : AnalyticAt ℝ a z := (coordinate_analytic f hf e i z hi).restrictScalars
  have hD : fderiv ℝ b z = (fderiv ℝ t (a z)).comp (fderiv ℝ a z) :=
    hl.fderiv_eq.trans (fderiv_comp z hta.differentiableAt ha.differentiableAt)
  have hx : affineInclusion i (a z) ∈ (rawChart j).source := by
    rw [← rawChart_symm_apply]
    exact ht.2
  have heq := FubiniStudyProjectiveAtlas.coordinateForm_compatible i j hx
  change form a z = form b z
  simp only [form, hl.eq_of_nhds, hD]
  ext v
  exact (congrArg
    (fun (η : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) => η (fun k => fderiv ℝ a z (v k))) heq).symm

private def onChart (e : Chart X) (z : Coordinates X) :
    (Coordinates X) [⋀^Fin 2]→L[ℝ] ℝ := by
  classical
  exact if hz : z ∈ e.val.target then
    form (coordinates f e (Classical.choose (covers f e z hz))) z else 0

private theorem onChart_eq (hf : IsHolomorphicMap X (ProjectiveAnalyticSpace.manifold n) f)
    (e : Chart X) (i : Fin (n + 1)) {z : Coordinates X} (hi : z ∈ domain f e i) :
    onChart f e z = form (coordinates f e i) z := by
  classical
  rw [onChart, dif_pos hi.1]
  exact overlap f hf e _ i (Classical.choose_spec (covers f e z hi.1)) hi

private theorem onChart_germ (hf : IsHolomorphicMap X (ProjectiveAnalyticSpace.manifold n) f)
    (e : Chart X) (i : Fin (n + 1)) {z : Coordinates X} (hi : z ∈ domain f e i) :
    onChart f e =ᶠ[𝓝 z] form (coordinates f e i) := by
  filter_upwards [(domain_open f e i).mem_nhds hi] with w hw
  exact onChart_eq f hf e i hw

private theorem compatible (hf : IsHolomorphicMap X (ProjectiveAnalyticSpace.manifold n) f)
    (e g : Chart X) (x : X.space) (he : x ∈ e.val.source) (hg : x ∈ g.val.source)
    (v : Fin 2 → Coordinates X) :
    onChart f e (e.val x) v = onChart f g (g.val x)
      (fun k => fderiv ℝ (fun w => g.val (e.val.symm w)) (e.val x) (v k)) := by
  obtain ⟨i, hi⟩ := chartSource_covers (f x)
  have hraw : f x ∈ (rawChart i).source := (rawChart_source i).symm ▸ hi
  have he' : e.val x ∈ domain f e i := by
    refine ⟨e.val.map_source he, ?_⟩
    change f (e.val.symm (e.val x)) ∈ (rawChart i).source
    rw [e.val.left_inv he]
    exact hraw
  have hg' : g.val x ∈ domain f g i := by
    refine ⟨g.val.map_source hg, ?_⟩
    change f (g.val.symm (g.val x)) ∈ (rawChart i).source
    rw [g.val.left_inv hg]
    exact hraw
  let t : Coordinates X → Coordinates X := fun w => g.val (e.val.symm w)
  let b := coordinates f g i
  have ht : e.val x ∈ e.val.target ∩ e.val.symm ⁻¹' g.val.source := by
    refine ⟨he'.1, ?_⟩
    change e.val.symm (e.val x) ∈ g.val.source
    rw [e.val.left_inv he]
    exact hg
  have hvalue : t (e.val x) = g.val x := congrArg g.val (e.val.left_inv he)
  have hta : AnalyticAt ℝ t (e.val x) :=
    (X.analytic_transition e.val e.property g.val g.property _ ht).restrictScalars
  have hba : AnalyticAt ℝ b (t (e.val x)) := by
    rw [hvalue]
    exact (coordinate_analytic f hf g i _ hg').restrictScalars
  have hloc : coordinates f e i =ᶠ[𝓝 (e.val x)] b ∘ t := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm g.val.open_source).mem_nhds ht]
      with w hw
    change rawChart i (f (e.val.symm w)) =
      rawChart i (f (g.val.symm (g.val (e.val.symm w))))
    rw [g.val.left_inv hw.2]
  have hd := hloc.fderiv_eq.trans (fderiv_comp _ hba.differentiableAt hta.differentiableAt)
  rw [onChart_eq f hf e i he', onChart_eq f hf g i hg']
  simp only [form, hloc.eq_of_nhds, hd]
  change coordinateFubiniStudy (b (t (e.val x)))
      (fun k => fderiv ℝ b (t (e.val x)) (fderiv ℝ t (e.val x) (v k))) =
    coordinateFubiniStudy (b (g.val x))
      (fun k => fderiv ℝ b (g.val x) (fderiv ℝ t (e.val x) (v k)))
  rw [hvalue]

/-- The pullback of Fubini–Study along a holomorphic immersion satisfies all
fields of the chapter's original coordinate definition of a Kähler form. -/
def pullback (hf : IsHolomorphicImmersion X (ProjectiveAnalyticSpace.manifold n) f) : KahlerForm X where
  form := onChart f
  zero_outside e z hz := by classical exact dif_neg hz
  smooth e z hz := by
    obtain ⟨i, hi⟩ := covers f e z hz
    exact ((smoothAt (coordinate_analytic f hf.1 e i z hi)).congr_of_eventuallyEq
      (onChart_germ f hf.1 e i hi)).contDiffWithinAt
  compatible := compatible f hf.1
  type_one_one e z hz u v := by
    obtain ⟨i, hi⟩ := covers f e z hz
    rw [onChart_eq f hf.1 e i hi]
    exact i_invariant (coordinate_analytic f hf.1 e i z hi) u v
  positive e z hz v hv := by
    obtain ⟨i, hi⟩ := covers f e z hz
    rw [onChart_eq f hf.1 e i hi]
    have he : e.val.symm z ∈ e.val.source := e.val.map_target hz
    have hright := e.val.right_inv hz
    have hd := ChartImmersionDerivative.injective f hf (e.val.symm z) e
      (ProjectiveAnalyticSpace.chart i) he hi.2
    rw [hright] at hd
    exact positive (coordinate_analytic f hf.1 e i z hi) hd hv
  closed e z hz := by
    obtain ⟨i, hi⟩ := covers f e z hz
    unfold extDeriv
    rw [(onChart_germ f hf.1 e i hi).fderiv_eq]
    exact closedAt (coordinate_analytic f hf.1 e i z hi)

theorem projective_variety (X : ProjectiveVariety) : Nonempty (KahlerForm X.variety.analytic) :=
  ⟨pullback (ChosenProjectiveLineCoordinates.projectiveEmbeddingLineMap X)
    (ChosenProjectiveLineCoordinates.projectiveEmbeddingLineMap_immersion X)⟩

end CodexAIGC.ProjectiveKahlerPullback

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- The pullback of Fubini–Study along the original projective embedding. -/
theorem projectiveVariety_hasKahlerForm (X : ProjectiveVariety) :
    Nonempty (KahlerForm X.variety.analytic) :=
  CodexAIGC.ProjectiveKahlerPullback.projective_variety X

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
