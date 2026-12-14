import CodexAIGCRealAlternatingKernelCriterion
import CodexAIGCRealAlternatingSnocExt
import CodexAIGCRealRightAlternatingWedge
import CodexAIGCRealRightWedgeAlternatize
import CodexAIGCRealLinearWedgeDifferential
import CodexAIGCRealClosedWedgeDifferential
import CodexAIGCComplexDlogClosed
import CodexAIGCRealAlternatingRightSwap
import CodexAIGCExteriorDerivativeRestrictScalars
import CodexAIGCHolomorphicSmoothDifferential
import CodexAIGCHolomorphicSmoothDifferentialProbe
import CodexAIGCDlogChartChange
import CodexAIGCCh04Sec01StatementsBase
import CodexAIGCManifoldComplexPullback
import CodexAIGCManifoldComplexDeRhamComplex
import CodexAIGCManifoldComplexDeRhamPullback
import CodexAIGCNativeSheafWeightedMaps
import CodexAIGCContinuousAlternatingWedge
import CodexAIGCFiniteAlternatingWedge
import CodexAIGCHolomorphicFormSmoothSection
import CodexAIGCHolomorphicGradedGlobalZero
import CodexAIGCSNCComplementLocallyConstant
import CodexAIGCManifoldComplexDeRhamZeroCohomology

/-! IV.1, Remark 4.4: actual smooth logarithmic forms and their graded-cohomology
quotient. This uses the existing genuine alternating cotangent bundle and exterior
derivative. Construction proofs remain explicitly admitted when not already available. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData ManifoldDifferentialForms

@[reducible] def atlasChartedSpace (X : AnalyticManifold) : ChartedSpace (Coordinates X) X.space where
  atlas := X.atlas
  chartAt x := Classical.choose (X.covers x)
  mem_chart_source x := (Classical.choose_spec (X.covers x)).2
  chart_mem_atlas x := (Classical.choose_spec (X.covers x)).1

theorem atlasRealManifold (X : AnalyticManifold) :
    letI := atlasChartedSpace X
    IsManifold (𝓘(ℝ, Coordinates X)) ∞ X.space := by
  letI := atlasChartedSpace X
  apply isManifold_of_contDiffOn
  intro e f he hf
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ,
    OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source]
  exact ((X.analytic_transition e he f hf).restrictScalars
    (𝕜 := ℝ)).contDiffOn_of_completeSpace (n := ∞)

abbrev SmoothForms (X : AnalyticManifold) (V : Opens X.space) (p : ℕ) : Type :=
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  SmoothComplexForm (M := V) (𝓘(ℝ, Coordinates X)) p

instance smoothFormsAddCommGroup (X : AnalyticManifold) (V : Opens X.space) (p : ℕ) :
    AddCommGroup (SmoothForms X V p) := by
  dsimp only [SmoothForms]
  infer_instance

instance smoothFormsModule (X : AnalyticManifold) (V : Opens X.space) (p : ℕ) :
    Module ℂ (SmoothForms X V p) := by
  dsimp only [SmoothForms]
  infer_instance

def smoothD (X : AnalyticManifold) (V : Opens X.space) (p : ℕ) :
    SmoothForms X V p →ₗ[ℂ] SmoothForms X V (p+1) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact complexExteriorDerivativeLinear (M := V) (𝓘(ℝ, Coordinates X)) p

def smoothRestrict (X : AnalyticManifold) {V W : Opens X.space} (h : W ≤ V) (p : ℕ) :
    SmoothForms X V p →ₗ[ℂ] SmoothForms X W p := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact complexPullbackLinear (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X)) p
    (fun x : W => (⟨x.val, h x.property⟩ : V)) (contMDiff_inclusion h)

theorem smoothD_squared (X : AnalyticManifold) (V : Opens X.space) (p : ℕ) :
    (smoothD X V (p+1)).comp (smoothD X V p) = 0 := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  apply LinearMap.ext
  intro a
  exact complexExteriorDerivative_squared (𝓘(ℝ, Coordinates X)) a

/-- Exterior product on the actual real alternating fibres, with complex coefficients. -/
def realWedgeValue {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (p q : ℕ) (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ)
    (v : Fin (p+q) → E) : ℂ :=
  ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
    ∑ s : Equiv.Perm (Fin (p+q)), (Equiv.Perm.sign s : ℤ) *
      a (fun i => v (s (Fin.castAdd q i))) *
      b (fun j => v (s (Fin.natAdd p j)))

theorem exists_realWedge {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (p q : ℕ) (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) :
    ∃ c : E [⋀^Fin (p+q)]→L[ℝ] ℂ, ∀ v, c v = realWedgeValue p q a b v := by
  exact CodexAIGC.ContinuousAlternatingWedge.exists_wedge p q a b

def realWedge {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {p q : ℕ} (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) :
    E [⋀^Fin (p+q)]→L[ℝ] ℂ := Classical.choose (exists_realWedge p q a b)

/-- Pointwise exterior product, specifying its value on every tangent tuple.
Existence is the basic smooth-bundle closure lemma, independently of any Hodge result. -/
theorem exists_smoothWedge (X : AnalyticManifold) (V : Opens X.space) (p q : ℕ)
    (a : SmoothForms X V p) (b : SmoothForms X V q) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ∃ c : SmoothForms X V (p+q), ∀ y : V,
      ∀ v : Fin (p+q) → TangentSpace (𝓘(ℝ, Coordinates X)) y,
        c y v = realWedgeValue p q (a y) (b y) v := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  refine ⟨⟨fun y => realWedge (a y) (b y), ?_⟩, ?_⟩
  · intro y₀
    apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
    refine ⟨contMDiffAt_id, ?_⟩
    have ha := ((contMDiffAt_continuousAlternatingMap_bundle _).mp (a.contMDiff y₀)).2
    have hb := ((contMDiffAt_continuousAlternatingMap_bundle _).mp (b.contMDiff y₀)).2
    have h := (CodexAIGC.FiniteAlternatingWedge.contDiff_wedge
      (E := Coordinates X) p q ∞).contDiffAt.comp_contMDiffAt (ha.prodMk_space hb)
    convert h using 1 <;> first
    | rfl
    | funext y
      ext v
      simp only [ContinuousAlternatingMap.inCoordinates,
        Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.continuousLinearMapAt_trivialization,
        ContinuousLinearMap.compContinuousAlternatingMap_coe,
        ContinuousLinearMap.id_apply, Function.comp_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, realWedge]
      rw [Classical.choose_spec (exists_realWedge p q (a y) (b y)),
        CodexAIGC.FiniteAlternatingWedge.wedge_apply]
      rfl
  · intro y v
    exact Classical.choose_spec (exists_realWedge p q (a y) (b y)) v

def smoothWedge (X : AnalyticManifold) (V : Opens X.space) {p q : ℕ}
    (a : SmoothForms X V p) (b : SmoothForms X V q) : SmoothForms X V (p+q) :=
  Classical.choose (exists_smoothWedge X V p q a b)

/-- The inverse of evaluation of a degree-zero form, for a genuine smooth function. -/
theorem exists_smoothZeroForm (X : AnalyticManifold) (V : Opens X.space)
    (f : V → ℂ)
    (hf : letI := atlasChartedSpace X
      letI := atlasRealManifold X
      ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℂ)) ∞ f) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ∃ a : SmoothForms X V 0, ∀ y, a y (fun i : Fin 0 => Fin.elim0 i) = f y := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  refine ⟨⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
    (TangentSpace (𝓘(ℝ, Coordinates X)) y) (Fin 0) (f y), ?_⟩, fun _ => rfl⟩
  intro y₀
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have h := ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Coordinates X) ℂ
    (Fin 0)).toContinuousLinearEquiv.contDiff (n := ∞)).contDiffAt.comp_contMDiffAt (hf y₀)
  convert h using 1 <;> first
  | rfl
  | funext y
    ext v
    simp [ContinuousAlternatingMap.inCoordinates, Bundle.Trivial.fiberBundle_trivializationAt',
      ContinuousAlternatingMap.compContinuousLinearMap_apply]

def smoothZeroForm (X : AnalyticManifold) (V : Opens X.space)
    (f : V → ℂ)
    (hf : letI := atlasChartedSpace X
      letI := atlasRealManifold X
      ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℂ)) ∞ f) : SmoothForms X V 0 :=
  Classical.choose (exists_smoothZeroForm X V f hf)

theorem exists_smoothMultiply (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)
    (f : V → ℂ)
    (hf : letI := atlasChartedSpace X
      letI := atlasRealManifold X
      ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℂ)) ∞ f)
    (a : SmoothForms X V p) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ∃ b : SmoothForms X V p, ∀ y : V,
      ∀ v : Fin p → TangentSpace (𝓘(ℝ, Coordinates X)) y, b y v = f y * a y v := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  have hr : ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℝ)) ∞ (fun y : V => (f y).re) :=
    Complex.reCLM.contDiff.contMDiff.comp hf
  have hi : ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℝ)) ∞ (fun y : V => (f y).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hf
  let ar : SmoothForms X V p := ⟨fun y => (f y).re • a y, hr.smul_section a.contMDiff⟩
  let ai : SmoothForms X V p := ⟨fun y => (f y).im • a y, hi.smul_section a.contMDiff⟩
  refine ⟨ar + Complex.I • ai, ?_⟩
  intro y v
  change (f y).re • (a y v) + Complex.I * ((f y).im • (a y v)) = f y * a y v
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul,
    mul_comm Complex.I ((f y).im : ℂ), Complex.re_add_im]

def smoothMultiply (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)
    (f : V → ℂ)
    (hf : letI := atlasChartedSpace X
      letI := atlasRealManifold X
      ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℂ)) ∞ f)
    (a : SmoothForms X V p) : SmoothForms X V p :=
  Classical.choose (exists_smoothMultiply X V p f hf a)

/-- The genuine smooth one-form df/f, using the existing native exterior derivative. -/
def smoothDlog {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {x : X.space} (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) (i : Fin c.branches) :
    SmoothForms X (V ⊓ D.openComplement) 1 := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  let W : Opens X.space := V ⊓ D.openComplement
  let f : W → ℂ := fun y => c.chart.val y.val (Fin.castLE c.branches_le i)
  have hc : ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X)) ∞
      (fun y : W => c.chart.val y.val) := by
    intro y
    have hm : c.chart.val ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates X)) ∞ X.space :=
      IsManifold.subset_maximalAtlas c.chart.property
    exact (contMDiffAt_of_mem_maximalAtlas hm (hV y.property.1)).comp y
      (contMDiff_subtype_val y)
  let L : Coordinates X →L[ℂ] ℂ := ContinuousLinearMap.proj (Fin.castLE c.branches_le i)
  have hf : ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℂ)) ∞ f :=
    ((L.restrictScalars ℝ).contDiff.contMDiff).comp hc
  have hn (y : W) : f y ≠ 0 := by
    intro hy
    have hD : y.val ∈ D.component (c.label i) :=
      (c.component_equation (c.label i) y.val (hV y.property.1)).2 ⟨i,rfl,hy⟩
    exact y.property.2 (Set.mem_iUnion.2 ⟨c.label i,hD⟩)
  let a : SmoothForms X W 0 := smoothZeroForm X W f hf
  have hInv : ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℂ)) ∞ (fun y => (f y)⁻¹) := by
    intro y
    have h : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (f y) := analyticAt_inv (hn y)
    exact (h.restrictScalars (𝕜 := ℝ)).contDiffAt.contMDiffAt.comp y (hf y)
  exact smoothMultiply X W 1 (fun y => (f y)⁻¹) hInv (smoothD X W 0 a)

section CodexSmoothLogLocalOperations

namespace CodexSmoothLogRestrictionProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
variable {X : AnalyticManifold}

private theorem restrict_apply {V W : Opens X.space} (h : W ≤ V) (p : ℕ)
    (a : SmoothForms X V p) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ∀ (y : W) (v : Fin p → TangentSpace (𝓘(ℝ, Coordinates X)) y),
      smoothRestrict X h p a y v =
        a ⟨y.val,h y.property⟩
          (fun i => mfderiv (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X))
            (fun x : W => (⟨x.val,h x.property⟩ : V)) y (v i)) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact complexPullback_apply (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X))
    (fun x : W => (⟨x.val,h x.property⟩ : V)) (contMDiff_inclusion h) a

private theorem restrict_comp {U V W : Opens X.space} (h : V ≤ U) (k : W ≤ V) (p : ℕ)
    (a : SmoothForms X U p) :
    smoothRestrict X k p (smoothRestrict X h p a) =
      smoothRestrict X (le_trans k h) p a := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact (complexPullback_comp (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X))
    (𝓘(ℝ, Coordinates X))
    (fun x : W => (⟨x.val,k x.property⟩ : V)) (contMDiff_inclusion k)
    (fun x : V => (⟨x.val,h x.property⟩ : U)) (contMDiff_inclusion h) a).symm

private theorem wedge_apply (V : Opens X.space) {p q : ℕ}
    (a : SmoothForms X V p) (b : SmoothForms X V q) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ∀ (y : V) (v : Fin (p+q) → TangentSpace (𝓘(ℝ, Coordinates X)) y),
      smoothWedge X V a b y v = realWedgeValue p q (a y) (b y) v := by
  exact Classical.choose_spec (exists_smoothWedge X V p q a b)

private theorem multiply_apply (V : Opens X.space) (p : ℕ) (f : V → ℂ)
    (hf : letI := atlasChartedSpace X
      letI := atlasRealManifold X
      ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℂ)) ∞ f)
    (a : SmoothForms X V p) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ∀ (y : V) (v : Fin p → TangentSpace (𝓘(ℝ, Coordinates X)) y),
      smoothMultiply X V p f hf a y v = f y * a y v := by
  exact Classical.choose_spec (exists_smoothMultiply X V p f hf a)

private theorem wedge_restrict {V W : Opens X.space} (h : W ≤ V) {p q : ℕ}
    (a : SmoothForms X V p) (b : SmoothForms X V q) :
    smoothRestrict X h (p+q) (smoothWedge X V a b) =
      smoothWedge X W (smoothRestrict X h p a) (smoothRestrict X h q b) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  apply ContMDiffSection.ext
  intro y
  ext v
  change complexPullback (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X))
    (fun x : W => (⟨x.val,h x.property⟩ : V)) (contMDiff_inclusion h)
    (smoothWedge X V a b) y v = _
  rw [complexPullback_apply,wedge_apply,wedge_apply]
  unfold realWedgeValue
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  simp only [restrict_apply]

private theorem zeroForm_apply (V : Opens X.space) (f : V → ℂ)
    (hf : letI := atlasChartedSpace X
      letI := atlasRealManifold X
      ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℂ)) ∞ f)
    (y : V) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ∀ v : Fin 0 → TangentSpace (𝓘(ℝ, Coordinates X)) y,
      smoothZeroForm X V f hf y v = f y := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  intro v
  have he : v = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  rw [he]
  exact Classical.choose_spec (exists_smoothZeroForm X V f hf) y

private theorem zeroForm_restrict {V W : Opens X.space} (h : W ≤ V) (f : V → ℂ)
    (hf : letI := atlasChartedSpace X
      letI := atlasRealManifold X
      ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℂ)) ∞ f) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    smoothRestrict X h 0 (smoothZeroForm X V f hf) =
      smoothZeroForm X W (fun y => f ⟨y.val,h y.property⟩)
        (hf.comp (contMDiff_inclusion h)) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  apply ContMDiffSection.ext
  intro y
  ext v
  change complexPullback (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X))
    (fun x : W => (⟨x.val,h x.property⟩ : V)) (contMDiff_inclusion h)
    (smoothZeroForm X V f hf) y v = _
  rw [complexPullback_apply,zeroForm_apply,zeroForm_apply]

private theorem multiply_restrict {V W : Opens X.space} (h : W ≤ V) (p : ℕ)
    (f : V → ℂ)
    (hf : letI := atlasChartedSpace X
      letI := atlasRealManifold X
      ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℂ)) ∞ f)
    (a : SmoothForms X V p) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    smoothRestrict X h p (smoothMultiply X V p f hf a) =
      smoothMultiply X W p (fun y => f ⟨y.val,h y.property⟩)
        (hf.comp (contMDiff_inclusion h)) (smoothRestrict X h p a) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  apply ContMDiffSection.ext
  intro y
  ext v
  change complexPullback (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X))
    (fun x : W => (⟨x.val,h x.property⟩ : V)) (contMDiff_inclusion h)
    (smoothMultiply X V p f hf a) y v = _
  rw [complexPullback_apply,multiply_apply,multiply_apply]
  rw [restrict_apply]

private theorem differential_restrict {V W : Opens X.space} (h : W ≤ V) (p : ℕ)
    (a : SmoothForms X V p) :
    smoothD X W p (smoothRestrict X h p a) =
      smoothRestrict X h (p+1) (smoothD X V p a) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact LinearMap.congr_fun
    (complexExteriorDerivativeLinear_comp_pullbackLinear
      (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X)) p
      (fun x : W => (⟨x.val,h x.property⟩ : V)) (contMDiff_inclusion h)) a

end CodexSmoothLogRestrictionProof

namespace CodexSmoothFormLocalOperationsProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms CodexSmoothLogRestrictionProof
variable {X : AnalyticManifold}
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem inclusion_derivative {V W : Opens X.space} (h : W ≤ V) (y : W) :
    mfderiv (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X))
      (fun x : W => (⟨x.val,h x.property⟩ : V)) y =
      (ContinuousLinearMap.id ℝ (Coordinates X)) := by
  let f : W → V := fun x => ⟨x.val,h x.property⟩
  have hfs : ContMDiff (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X)) ∞ f :=
    contMDiff_inclusion h
  have hf : MDifferentiableAt (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X)) f y :=
    (hfs y).mdifferentiableAt (by simp)
  rw [hf.mfderiv]
  simp only [ModelWithCorners.range_eq_univ,fderivWithin_univ]
  have he : writtenInExtChartAt (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X)) y f =ᶠ[
      nhds (extChartAt (𝓘(ℝ,Coordinates X)) y y)] id := by
    filter_upwards [(isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y)] with z hz
    change chartAt (Coordinates X) y ((chartAt (Coordinates X) y).symm z) = z
    apply (chartAt (Coordinates X) y).right_inv
    simpa only [extChartAt,OpenPartialHomeomorph.extend_target,
      modelWithCornersSelf_coe_symm,Set.preimage_id,ModelWithCorners.range_eq_univ,
      Set.inter_univ] using hz
  rw [he.fderiv_eq]
  exact fderiv_id

private theorem restrict_value {V W : Opens X.space} (h : W ≤ V) (p : ℕ)
    (a : SmoothForms X V p) (y : W)
    (v : Fin p → TangentSpace (𝓘(ℝ,Coordinates X)) y) :
    smoothRestrict X h p a y v = a ⟨y.val,h y.property⟩ v := by
  rw [restrict_apply,inclusion_derivative]
  rfl

private theorem holo_value (V : Opens X.space) (p : ℕ) (a : HolomorphicForm X V p)
    (y : V) (v : Fin p → TangentSpace (𝓘(ℝ,Coordinates X)) y) :
    HolomorphicFormSmoothSection.form X V p a y v =
      a.val (AnalyticRealAtlas.selectedAtlasChart X y.val)
        ((AnalyticRealAtlas.selectedAtlasChart X y.val).val y.val) v := by
  exact congrArg (fun b => b v) (HolomorphicChartRealDictionary.values_eq X V p a y)

private theorem holo_restrict {V W : Opens X.space} (h : W ≤ V) (p : ℕ)
    (a : HolomorphicForm X V p) :
    HolomorphicFormSmoothSection.form X W p (formRestrict X h p a) =
      smoothRestrict X h p (HolomorphicFormSmoothSection.form X V p a) := by
  classical
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [holo_value,restrict_value,holo_value]
  let e := AnalyticRealAtlas.selectedAtlasChart X y.val
  have he : y.val ∈ e.val.source := (Classical.choose_spec (X.covers y.val)).2
  have hz : e.val y.val ∈ chartDomain X W e := by
    refine ⟨e.val.map_source he,?_⟩
    rw [Set.mem_preimage,e.val.left_inv he,W.isOpen.interior_eq]
    exact y.property
  change (if e.val y.val ∈ chartDomain X W e then a.val e (e.val y.val) else 0) v = _
  rw [if_pos hz]

private theorem point_domain (V : Opens X.space) (e : Chart X) (y : V)
    (he : y.val ∈ e.val.source) : e.val y.val ∈ chartDomain X V e := by
  refine ⟨e.val.map_source he,?_⟩
  change e.val.symm (e.val y.val) ∈ interior (V : Set X.space)
  rw [e.val.left_inv he,V.isOpen.interior_eq]
  exact y.property

private theorem selected_domain (V : Opens X.space) (y : V) :
    (AnalyticRealAtlas.selectedAtlasChart X y.val).val y.val ∈
      chartDomain X V (AnalyticRealAtlas.selectedAtlasChart X y.val) :=
  point_domain V _ y (Classical.choose_spec (X.covers y.val)).2

private theorem holo_wedge (V : Opens X.space) {p q : ℕ}
    (a : HolomorphicForm X V p) (b : HolomorphicForm X V q) :
    HolomorphicFormSmoothSection.form X V (p+q) (HolomorphicChartOperations.wedge a b) =
      smoothWedge X V (HolomorphicFormSmoothSection.form X V p a)
        (HolomorphicFormSmoothSection.form X V q b) := by
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [holo_value,wedge_apply]
  change localWedge X
      (a.val (AnalyticRealAtlas.selectedAtlasChart X y.val)
        ((AnalyticRealAtlas.selectedAtlasChart X y.val).val y.val))
      (b.val (AnalyticRealAtlas.selectedAtlasChart X y.val)
        ((AnalyticRealAtlas.selectedAtlasChart X y.val).val y.val)) v = _
  rw [localWedge_apply]
  dsimp only [wedgeValue,realWedgeValue]
  simp only [holo_value]

private theorem holo_scalar (V : Opens X.space) (e : Chart X)
    (hV : (V : Set X.space) ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : ∀ y ∈ interior (V : Set X.space), AnalyticAt ℂ q (e.val y))
    (hf : ContMDiff (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,ℂ)) ∞
      (fun y : V => q (e.val y.val))) :
    HolomorphicFormSmoothSection.form X V 0 (HolomorphicChartOperations.scalar e hV q hq) =
      smoothZeroForm X V (fun y : V => q (e.val y.val)) hf := by
  classical
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [holo_value,zeroForm_apply]
  change (if (AnalyticRealAtlas.selectedAtlasChart X y.val).val y.val ∈
      chartDomain X V (AnalyticRealAtlas.selectedAtlasChart X y.val) then
      ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0)
        (q (e.val ((AnalyticRealAtlas.selectedAtlasChart X y.val).val.symm
          ((AnalyticRealAtlas.selectedAtlasChart X y.val).val y.val)))) else 0) v = _
  rw [if_pos (selected_domain V y),
    (AnalyticRealAtlas.selectedAtlasChart X y.val).val.left_inv
      (Classical.choose_spec (X.covers y.val)).2]
  rfl

private theorem holo_scalar_product (V : Opens X.space) (e : Chart X)
    (hV : (V : Set X.space) ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : ∀ y ∈ interior (V : Set X.space), AnalyticAt ℂ q (e.val y))
    (hf : ContMDiff (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,ℂ)) ∞
      (fun y : V => q (e.val y.val))) (p : ℕ) (a : HolomorphicForm X V p) :
    HolomorphicFormSmoothSection.form X V p
        (HolomorphicLocalScalarProduct.form e hV q hq a) =
      smoothMultiply X V p (fun y : V => q (e.val y.val)) hf
        (HolomorphicFormSmoothSection.form X V p a) := by
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [holo_value,multiply_apply,HolomorphicLocalScalarProduct.formula _ _ _ _ _ _ _
    (selected_domain V y)]
  rw [(AnalyticRealAtlas.selectedAtlasChart X y.val).val.left_inv
      (Classical.choose_spec (X.covers y.val)).2]
  change q (e.val y.val) * _ = q (e.val y.val) * _
  rw [holo_value]
  rfl

end CodexSmoothFormLocalOperationsProof

namespace CodexSmoothDlogHolomorphicProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open CodexSmoothFormLocalOperationsProof
variable {X : AnalyticManifold}
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem dlog (V : Opens X.space) (e : Chart X)
    (hV : (V : Set X.space) ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : ∀ y ∈ interior (V : Set X.space), AnalyticAt ℂ q (e.val y))
    (hn : ∀ y ∈ interior (V : Set X.space), q (e.val y) ≠ 0)
    (hf : ContMDiff (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,ℂ)) ∞
      (fun y : V => q (e.val y.val)))
    (hi : ContMDiff (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,ℂ)) ∞
      (fun y : V => (q (e.val y.val))⁻¹)) :
    HolomorphicFormSmoothSection.form X V 1 (HolomorphicChartOperations.dlog e hV q hq hn) =
      smoothMultiply X V 1 (fun y : V => (q (e.val y.val))⁻¹) hi
        (smoothD X V 0 (smoothZeroForm X V (fun y : V => q (e.val y.val)) hf)) := by
  unfold HolomorphicChartOperations.dlog
  rw [holo_scalar_product V e hV (fun z => (q z)⁻¹) _ hi]
  rw [← HolomorphicSmoothDifferentialProbe.differential]
  rw [holo_scalar V e hV q hq hf]
  rfl

private def coordinateForm (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) (i : Fin c.branches) :
    HolomorphicForm X (V ⊓ D.openComplement) 1 :=
  HolomorphicChartOperations.dlog c.chart (fun y hy => hV hy.1)
    (fun z : Coordinates X => z (Fin.castLE c.branches_le i))
    (fun _ _ => (ContinuousLinearMap.proj _ : Coordinates X →L[ℂ] ℂ).analyticAt _)
    (by
      intro y hy hzero
      have hy' := interior_subset hy
      have hD : y ∈ D.component (c.label i) :=
        (c.component_equation (c.label i) y (hV hy'.1)).2 ⟨i,rfl,hzero⟩
      exact hy'.2 (Set.mem_iUnion.2 ⟨c.label i,hD⟩))

private theorem coordinateForm_smooth (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) (i : Fin c.branches) :
    HolomorphicFormSmoothSection.form X (V ⊓ D.openComplement) 1
      (coordinateForm D c V hV i) = smoothDlog D c V hV i := by
  dsimp only [smoothDlog,coordinateForm]
  exact dlog _ _ _ _ _ _ _ _

end CodexSmoothDlogHolomorphicProof

namespace CodexSmoothWedgeOperationsProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms CodexSmoothLogRestrictionProof
variable {X : AnalyticManifold} (V : Opens X.space)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem wedge_value {p q : ℕ} (a : SmoothForms X V p) (b : SmoothForms X V q) (y : V) :
    smoothWedge X V a b y = RealAlternatingRightSwap.wedge (a y) (b y) := by
  ext v
  rw [wedge_apply,RealAlternatingRightSwap.wedge_apply]
  rfl

private theorem add_left {p q : ℕ} (a b : SmoothForms X V p) (c : SmoothForms X V q) :
    smoothWedge X V (a+b) c = smoothWedge X V a c + smoothWedge X V b c := by
  apply ContMDiffSection.ext
  intro y
  change smoothWedge X V (a+b) c y = smoothWedge X V a c y + smoothWedge X V b c y
  rw [wedge_value,wedge_value,wedge_value]
  exact RealAlternatingRightSwap.wedge_add_left (a y) (b y) (c y)

private theorem add_right {p q : ℕ} (a : SmoothForms X V p) (b c : SmoothForms X V q) :
    smoothWedge X V a (b+c) = smoothWedge X V a b + smoothWedge X V a c := by
  apply ContMDiffSection.ext
  intro y
  change smoothWedge X V a (b+c) y = smoothWedge X V a b y + smoothWedge X V a c y
  rw [wedge_value,wedge_value,wedge_value]
  exact RealAlternatingRightSwap.wedge_add_right (a y) (b y) (c y)

private theorem smul_left {p q : ℕ} (r : ℂ) (a : SmoothForms X V p) (b : SmoothForms X V q) :
    smoothWedge X V (r • a) b = r • smoothWedge X V a b := by
  apply ContMDiffSection.ext
  intro y
  ext v
  change smoothWedge X V (r • a) b y v = r * smoothWedge X V a b y v
  rw [wedge_apply,wedge_apply]
  change realWedgeValue p q (r • a y) (b y) v = r * realWedgeValue p q (a y) (b y) v
  simp only [realWedgeValue,ContinuousAlternatingMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  ring

private theorem swap_right {p : ℕ} (a : SmoothForms X V p) (b c : SmoothForms X V 1) :
    smoothWedge X V (smoothWedge X V a b) c =
      - smoothWedge X V (smoothWedge X V a c) b := by
  apply ContMDiffSection.ext
  intro y
  change smoothWedge X V (smoothWedge X V a b) c y =
    - smoothWedge X V (smoothWedge X V a c) b y
  rw [wedge_value,wedge_value,wedge_value,wedge_value]
  exact RealAlternatingRightSwap.swap_right (a y) (b y) (c y)

end CodexSmoothWedgeOperationsProof

end CodexSmoothLogLocalOperations

section CodexSmoothDifferentialLocalOperations

namespace CodexSmoothWedgeCoefficientsProof
open scoped Manifold ContDiff Bundle Topology
open Bundle FiberBundle Filter
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
variable {X : AnalyticManifold} (V : Opens X.space)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem coefficients_wedge {p q : ℕ} (a : SmoothForms X V p) (b : SmoothForms X V q)
    (y₀ : V) (z : Coordinates X) :
    coefficientChartCoefficients (𝓘(ℝ,Coordinates X)) (smoothWedge X V a b) y₀ z =
      RealAlternatingRightSwap.wedge
        (coefficientChartCoefficients (𝓘(ℝ,Coordinates X)) a y₀ z)
        (coefficientChartCoefficients (𝓘(ℝ,Coordinates X)) b y₀ z) := by
  let y := (extChartAt (𝓘(ℝ,Coordinates X)) y₀).symm z
  change ContinuousAlternatingMap.inCoordinates
    (E₁ := TangentSpace (𝓘(ℝ,Coordinates X))) (E₂ := Bundle.Trivial V ℂ)
    (Coordinates X) ℂ y₀ y y₀ y (smoothWedge X V a b y) = _
  rw [CodexSmoothWedgeOperationsProof.wedge_value]
  change ContinuousAlternatingMap.inCoordinates
    (E₁ := TangentSpace (𝓘(ℝ,Coordinates X))) (E₂ := Bundle.Trivial V ℂ)
    (Coordinates X) ℂ y₀ y y₀ y (RealAlternatingRightSwap.wedge (a y) (b y)) =
    RealAlternatingRightSwap.wedge
      (ContinuousAlternatingMap.inCoordinates
        (E₁ := TangentSpace (𝓘(ℝ,Coordinates X))) (E₂ := Bundle.Trivial V ℂ)
        (Coordinates X) ℂ y₀ y y₀ y (a y))
      (ContinuousAlternatingMap.inCoordinates
        (E₁ := TangentSpace (𝓘(ℝ,Coordinates X))) (E₂ := Bundle.Trivial V ℂ)
        (Coordinates X) ℂ y₀ y y₀ y (b y))
  unfold ContinuousAlternatingMap.inCoordinates
  have htriv (w : ℂ) : (Bundle.Trivial.trivialization V ℂ).continuousLinearMapAt ℝ y w = w :=
    Trivialization.continuousLinearMapAt_apply_of_mem
      (R := ℝ) (Bundle.Trivial.trivialization V ℂ) (by trivial) w
  ext v
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_apply,
    RealAlternatingRightSwap.wedge_apply,htriv]
  rfl

end CodexSmoothWedgeCoefficientsProof

namespace CodexSmoothClosedWedgeProof
open scoped Manifold ContDiff Bundle Topology
open Bundle FiberBundle Filter
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open CodexSmoothWedgeCoefficientsProof HolomorphicSmoothDifferential
variable {X : AnalyticManifold} (V : Opens X.space)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem differential_coefficients {p : ℕ} (a : SmoothForms X V p) (y : V)
    (z : Coordinates X) (hz : z ∈ (extChartAt (𝓘(ℝ,Coordinates X)) y).target) :
    coefficientChartCoefficients (𝓘(ℝ,Coordinates X)) (smoothD X V p a) y z =
      extDeriv (coefficientChartCoefficients (𝓘(ℝ,Coordinates X)) a y) z := by
  change coefficientChartCoefficients (𝓘(ℝ,Coordinates X))
    (complexExteriorDerivative (𝓘(ℝ,Coordinates X)) a) y z = _
  rw [complexChartCoefficients_exteriorDerivative (𝓘(ℝ,Coordinates X)) a y z hz]
  unfold extDerivWithin extDeriv
  rw [fderivWithin_of_isOpen (isOpen_extChartAt_target y) hz]

private theorem zero_coefficients (p : ℕ) (y : V) (z : Coordinates X) :
    coefficientChartCoefficients (𝓘(ℝ,Coordinates X)) (0 : SmoothForms X V p) y z = 0 := by
  let w := (extChartAt (𝓘(ℝ,Coordinates X)) y).symm z
  change ContinuousAlternatingMap.inCoordinates
    (E₁ := TangentSpace (𝓘(ℝ,Coordinates X))) (E₂ := Bundle.Trivial V ℂ)
    (Coordinates X) ℂ y w y w (0 : ContinuousAlternatingMap ℝ
      (TangentSpace (𝓘(ℝ,Coordinates X)) w) ℂ (Fin p)) = 0
  simp only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt']
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.coe_zero,Function.comp_apply,Pi.zero_apply,map_zero]

private theorem differential_right_closed {p : ℕ} (a : SmoothForms X V p) (b : SmoothForms X V 1)
    (hb : smoothD X V 1 b = 0) :
    smoothD X V (p+1) (smoothWedge X V a b) =
      smoothWedge X V (smoothD X V p a) b := by
  classical
  apply ContMDiffSection.ext
  intro y
  let z := extChartAt (𝓘(ℝ,Coordinates X)) y y
  have hz : z ∈ (extChartAt (𝓘(ℝ,Coordinates X)) y).target := mem_extChartAt_target y
  let A := coefficientChartCoefficients (𝓘(ℝ,Coordinates X)) a y
  let B := coefficientChartCoefficients (𝓘(ℝ,Coordinates X)) b y
  have hA : DifferentiableAt ℝ A z :=
    ((coefficientChartCoefficients_contDiffOn (𝓘(ℝ,Coordinates X)) a y).contDiffAt
      ((isOpen_extChartAt_target y).mem_nhds hz)).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B z :=
    ((coefficientChartCoefficients_contDiffOn (𝓘(ℝ,Coordinates X)) b y).contDiffAt
      ((isOpen_extChartAt_target y).mem_nhds hz)).differentiableAt (by simp)
  have hclosed : extDeriv B z = 0 := by
    rw [← differential_coefficients V b y z hz,hb]
    exact zero_coefficients V 2 y z
  calc
    _ = coefficientChartCoefficients (𝓘(ℝ,Coordinates X))
        (smoothD X V (p+1) (smoothWedge X V a b)) y z :=
      (coefficients_self X V (p+2) _ y).symm
    _ = extDeriv (coefficientChartCoefficients (𝓘(ℝ,Coordinates X))
        (smoothWedge X V a b) y) z := differential_coefficients V _ y z hz
    _ = extDeriv (fun w => RealAlternatingRightSwap.wedge (A w) (B w)) z := by
      rw [funext (coefficients_wedge V a b y)]
    _ = RealAlternatingRightSwap.wedge (extDeriv A z) (B z) :=
      RealClosedWedgeDifferential.right_closed_form B A z hB hA hclosed
    _ = RealAlternatingRightSwap.wedge (smoothD X V p a y) (b y) := by
      exact congrArg₂ (fun u v => RealAlternatingRightSwap.wedge u v)
        ((differential_coefficients V a y z hz).symm.trans
          (coefficients_self X V (p+1) _ y))
        (coefficients_self X V 1 b y)
    _ = smoothWedge X V (smoothD X V p a) b y :=
      (CodexSmoothWedgeOperationsProof.wedge_value V _ b y).symm

end CodexSmoothClosedWedgeProof

end CodexSmoothDifferentialLocalOperations

inductive SmoothLogExpression {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {x : X.space} (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) : ℕ → ℕ → Type
  | ordinary (p) (a : SmoothForms X V p) : SmoothLogExpression D c V hV p 0
  | add {p m} : SmoothLogExpression D c V hV p m →
      SmoothLogExpression D c V hV p m → SmoothLogExpression D c V hV p m
  | scale {p m} (r : ℂ) : SmoothLogExpression D c V hV p m →
      SmoothLogExpression D c V hV p m
  | logFactor {p m} (i : Fin c.branches) : SmoothLogExpression D c V hV p m →
      SmoothLogExpression D c V hV (p+1) (m+1)
  | increase {p m} : SmoothLogExpression D c V hV p m →
      SmoothLogExpression D c V hV p (m+1)

def SmoothLogExpression.evaluate {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} {c : AdaptedChart D.component x} {V : Opens X.space}
    {hV : (V : Set X.space) ⊆ c.chart.val.source} :
    ∀ {p m}, SmoothLogExpression D c V hV p m →
      SmoothForms X (V ⊓ D.openComplement) p
  | _, _, .ordinary p a => smoothRestrict X inf_le_left p a
  | _, _, .add a b => a.evaluate + b.evaluate
  | _, _, .scale r a => r • a.evaluate
  | _, _, .logFactor i a => smoothWedge X _ a.evaluate (smoothDlog D c V hV i)
  | _, _, .increase a => a.evaluate

/-- This local-generation condition is the smooth definition in Remark 4.4.
Ordinary smooth forms may contain dz and dbar(z); only the dlog factors are counted. -/
def SmoothLogWeightMembership {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ) (m : ℤ)
    (a : SmoothForms X (V ⊓ D.openComplement) p) : Prop :=
  if m < 0 then a = 0 else
    ∀ x ∈ V, ∃ c : AdaptedChart D.component x, ∃ O : Opens X.space,
      ∃ hO : O ≤ V, x ∈ O ∧ ∃ hC : (O : Set X.space) ⊆ c.chart.val.source,
        ∃ e : SmoothLogExpression D c O hC p m.toNat,
          smoothRestrict X (inf_le_inf hO le_rfl) p a = e.evaluate

section CodexSmoothLogClosureProofs

namespace CodexSmoothLogExpressionRestrictionProof
open MixedHodge.PetersSteenbrink.Ch04 CodexSmoothLogRestrictionProof
variable {X : AnalyticManifold}

private theorem dlog_restrict (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) {V W : Opens X.space}
    (hV : (V : Set X.space) ⊆ c.chart.val.source) (h : W ≤ V)
    (i : Fin c.branches) :
    smoothRestrict X (inf_le_inf h le_rfl) 1 (smoothDlog D c V hV i) =
      smoothDlog D c W (fun _y hy => hV (h hy)) i := by
  dsimp only [smoothDlog]
  rw [multiply_restrict,← differential_restrict,zeroForm_restrict]

private def restrict (D : SimpleNormalCrossingDivisor X) {x : X.space}
    {c : AdaptedChart D.component x} {V : Opens X.space}
    {hV : (V : Set X.space) ⊆ c.chart.val.source} :
    ∀ {p m}, SmoothLogExpression D c V hV p m →
      ∀ {W : Opens X.space} (h : W ≤ V),
        SmoothLogExpression D c W (fun _y hy => hV (h hy)) p m
  | _,_,.ordinary p a,_,h => .ordinary p (smoothRestrict X h p a)
  | _,_,.add a b,_,h => .add (restrict D a h) (restrict D b h)
  | _,_,.scale r a,_,h => .scale r (restrict D a h)
  | _,_,.logFactor i a,_,h => .logFactor i (restrict D a h)
  | _,_,.increase a,_,h => .increase (restrict D a h)

private theorem restrict_evaluate (D : SimpleNormalCrossingDivisor X) {x : X.space}
    {c : AdaptedChart D.component x} {V : Opens X.space}
    {hV : (V : Set X.space) ⊆ c.chart.val.source} {p m : ℕ}
    (a : SmoothLogExpression D c V hV p m) {W : Opens X.space} (h : W ≤ V) :
    (restrict D a h).evaluate =
      smoothRestrict X (inf_le_inf h le_rfl) p a.evaluate := by
  induction a with
  | ordinary p a =>
    dsimp only [restrict,SmoothLogExpression.evaluate]
    rw [restrict_comp,restrict_comp]
  | add a b ha hb =>
    dsimp only [restrict,SmoothLogExpression.evaluate]
    rw [ha,hb,map_add]
  | scale r a ha =>
    dsimp only [restrict,SmoothLogExpression.evaluate]
    rw [ha,map_smul]
  | logFactor i a ha =>
    dsimp only [restrict,SmoothLogExpression.evaluate]
    rw [ha,wedge_restrict,dlog_restrict D c hV h]
  | increase a ha => exact ha

private theorem membership_restrict (D : SimpleNormalCrossingDivisor X)
    {V W : Opens X.space} (h : W ≤ V) (p : ℕ) (m : ℤ)
    {a : SmoothForms X (V ⊓ D.openComplement) p}
    (ha : SmoothLogWeightMembership D V p m a) :
    SmoothLogWeightMembership D W p m
      (smoothRestrict X (inf_le_inf h le_rfl) p a) := by
  rw [SmoothLogWeightMembership] at ha ⊢
  split_ifs at ha ⊢ with hm
  · rw [ha,map_zero]
  intro x hx
  obtain ⟨c,O,hO,hxO,hC,e,he⟩ := ha x (h hx)
  let U := O ⊓ W
  have hU : U ≤ W := inf_le_right
  have hUO : U ≤ O := inf_le_left
  have hUC : (U : Set X.space) ⊆ c.chart.val.source := fun y hy => hC hy.1
  refine ⟨c,U,hU,⟨hxO,hx⟩,hUC,restrict D e hUO,?_⟩
  rw [restrict_evaluate,← he,restrict_comp,restrict_comp]

end CodexSmoothLogExpressionRestrictionProof

namespace CodexSmoothLogOrdinaryRightProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open CodexSmoothLogRestrictionProof
variable {X : AnalyticManifold}

private def regularRight (D : SimpleNormalCrossingDivisor X) {x : X.space}
    {c : AdaptedChart D.component x} {V : Opens X.space}
    {hV : (V : Set X.space) ⊆ c.chart.val.source} :
    ∀ {p m}, SmoothLogExpression D c V hV p m → SmoothForms X V 1 →
      SmoothLogExpression D c V hV (p+1) m
  | _,_,.ordinary p a,b => .ordinary (p+1) (smoothWedge X V a b)
  | _,_,.add a a',b => .add (regularRight D a b) (regularRight D a' b)
  | _,_,.scale r a,b => .scale r (regularRight D a b)
  | _,_,.logFactor i a,b => .scale (-1) (.logFactor i (regularRight D a b))
  | _,_,.increase a,b => .increase (regularRight D a b)

private theorem regularRight_evaluate (D : SimpleNormalCrossingDivisor X) {x : X.space}
    {c : AdaptedChart D.component x} {V : Opens X.space}
    {hV : (V : Set X.space) ⊆ c.chart.val.source} {p m : ℕ}
    (a : SmoothLogExpression D c V hV p m) (b : SmoothForms X V 1) :
    (regularRight D a b).evaluate =
      smoothWedge X (V ⊓ D.openComplement) a.evaluate (smoothRestrict X inf_le_left 1 b) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  induction a with
  | ordinary p a =>
    dsimp only [regularRight,SmoothLogExpression.evaluate]
    rw [wedge_restrict]
  | add a a' ha ha' =>
    dsimp only [regularRight,SmoothLogExpression.evaluate]
    rw [ha,ha',CodexSmoothWedgeOperationsProof.add_left]
  | scale r a ha =>
    dsimp only [regularRight,SmoothLogExpression.evaluate]
    rw [ha,CodexSmoothWedgeOperationsProof.smul_left]
  | logFactor i a ha =>
    dsimp only [regularRight,SmoothLogExpression.evaluate]
    rw [ha,CodexSmoothWedgeOperationsProof.swap_right]
    apply ContMDiffSection.ext
    intro y
    ext v
    change (-1 : ℂ) * (- _) = _
    simp only [neg_mul,one_mul,neg_neg]
    rfl
  | increase a ha => exact ha

end CodexSmoothLogOrdinaryRightProof

namespace CodexSmoothDlogChartChangeProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open CodexSmoothFormLocalOperationsProof CodexSmoothDlogHolomorphicProof
variable {X : AnalyticManifold}
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem chart_ext {V : Opens X.space} {p : ℕ} (e : Chart X)
    (hV : (V : Set X.space) ⊆ e.val.source) {a b : HolomorphicForm X V p}
    (h : ∀ z ∈ chartDomain X V e, a.val e z = b.val e z) : a = b := by
  apply Subtype.ext
  funext f z
  by_cases hz : z ∈ chartDomain X V f
  · ext v
    let y := f.val.symm z
    have hy : y ∈ interior (V : Set X.space) := hz.2
    have hf : y ∈ f.val.source := f.val.map_target hz.1
    have he : y ∈ e.val.source := hV (interior_subset hy)
    have hze : e.val y ∈ chartDomain X V e :=
      ⟨e.val.map_source he,by simpa only [Set.mem_preimage,e.val.left_inv he] using hy⟩
    have hA := a.property.1.2 f e y hy hf he v
    have hB := b.property.1.2 f e y hy hf he v
    rw [h _ hze] at hA
    simpa only [y,f.val.right_inv hz.1] using hA.trans hB.symm
  · rw [a.property.1.1 f z hz,b.property.1.1 f z hz]

private theorem coordinate_formula (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) (i : Fin c.branches)
    (z : Coordinates X) (hz : z ∈ chartDomain X (V ⊓ D.openComplement) c.chart) :
    (coordinateForm D c V hV i).val c.chart z =
      dlogCoordinate X (Fin.castLE c.branches_le i) z := by
  dsimp only [coordinateForm]
  rw [HolomorphicChartOperations.dlog_formula _ _ _ _ _ z hz]
  have hd : fderiv ℂ (fun w : Coordinates X => w (Fin.castLE c.branches_le i)) z =
      (ContinuousLinearMap.proj (Fin.castLE c.branches_le i) : Coordinates X →L[ℂ] ℂ) :=
    (ContinuousLinearMap.proj _ : Coordinates X →L[ℂ] ℂ).hasFDerivAt.fderiv
  rw [hd]
  rfl

private theorem coordinate_other (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c d : AdaptedChart D.component x) (V : Opens X.space)
    (_hc : (V : Set X.space) ⊆ c.chart.val.source)
    (hd : (V : Set X.space) ⊆ d.chart.val.source) (j : Fin d.branches)
    (z : Coordinates X) (hz : z ∈ chartDomain X (V ⊓ D.openComplement) c.chart) :
    (coordinateForm D d V hd j).val c.chart z =
      (dlogCoordinate X (Fin.castLE d.branches_le j)
        (d.chart.val (c.chart.val.symm z))).compContinuousLinearMap
        (fderiv ℂ (fun w => d.chart.val (c.chart.val.symm w)) z) := by
  let y := c.chart.val.symm z
  have hy : y ∈ V ⊓ D.openComplement := interior_subset hz.2
  have hyd : y ∈ d.chart.val.source := hd hy.1
  have hzd : d.chart.val y ∈ chartDomain X (V ⊓ D.openComplement) d.chart :=
    point_domain _ d.chart ⟨y,hy⟩ hyd
  ext v
  have h := (coordinateForm D d V hd j).property.1.2 c.chart d.chart y hz.2
    (c.chart.val.map_target hz.1) hyd v
  rw [coordinate_formula D d V hd j _ hzd] at h
  simpa only [y,c.chart.val.right_inv hz.1,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def] using h

private theorem branch_regular (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c d : AdaptedChart D.component x) (j : Fin d.branches) :
    ∃ O : Opens X.space, x ∈ O ∧
      ∃ hc : (O : Set X.space) ⊆ c.chart.val.source,
      ∃ hd : (O : Set X.space) ⊆ d.chart.val.source,
      ∃ b : SmoothForms X O 1, ∃ k : Option (Fin c.branches),
        smoothDlog D d O hd j = match k with
          | none => smoothRestrict X inf_le_left 1 b
          | some i => smoothDlog D c O hc i + smoothRestrict X inf_le_left 1 b := by
  classical
  obtain ⟨O,hx,hc,hd,b,k,hb⟩ := DlogChartChange.branch_regular c d j
  refine ⟨O,hx,hc,hd,HolomorphicFormSmoothSection.form X O 1 b,k,?_⟩
  let W := O ⊓ D.openComplement
  have hC : (W : Set X.space) ⊆ c.chart.val.source := fun y hy => hc hy.1
  have hn (z : Coordinates X) (hz : z ∈ chartDomain X W c.chart)
      (i : Fin c.branches) : z (Fin.castLE c.branches_le i) ≠ 0 := by
    intro hzero
    have hy := interior_subset hz.2
    have hD : c.chart.val.symm z ∈ D.component (c.label i) :=
      (c.component_equation (c.label i) _ (hc hy.1)).2
        ⟨i,rfl,by simpa only [c.chart.val.right_inv hz.1] using hzero⟩
    exact hy.2 (Set.mem_iUnion.2 ⟨c.label i,hD⟩)
  have hbW (z : Coordinates X) (hz : z ∈ chartDomain X W c.chart) :
      (formRestrict X (show (W : Set X.space) ⊆ O from Set.inter_subset_left) 1 b).val
        c.chart z = b.val c.chart z := by
    change (if z ∈ chartDomain X W c.chart then b.val c.chart z else 0) = _
    exact if_pos hz
  cases k with
  | none =>
    have hforms : coordinateForm D d O hd j =
        formRestrict X (show (W : Set X.space) ⊆ O from Set.inter_subset_left) 1 b := by
      apply chart_ext c.chart hC
      intro z hz
      rw [coordinate_other D c d O hc hd j z hz,hbW z hz]
      exact hb z ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩ (hn z hz)
    have h := congrArg (HolomorphicFormSmoothSection.form X W 1) hforms
    change HolomorphicFormSmoothSection.form X (O ⊓ D.openComplement) 1
      (coordinateForm D d O hd j) = _ at h
    rw [coordinateForm_smooth D d O hd j,holo_restrict] at h
    exact h
  | some i =>
    have hforms : coordinateForm D d O hd j = coordinateForm D c O hc i +
        formRestrict X (show (W : Set X.space) ⊆ O from Set.inter_subset_left) 1 b := by
      apply chart_ext c.chart hC
      intro z hz
      change (coordinateForm D d O hd j).val c.chart z =
        (coordinateForm D c O hc i).val c.chart z +
          (formRestrict X (show (W : Set X.space) ⊆ O from Set.inter_subset_left) 1 b).val c.chart z
      rw [coordinate_other D c d O hc hd j z hz,coordinate_formula D c O hc i z hz,hbW z hz]
      exact hb z ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩ (hn z hz)
    have h := congrArg (HolomorphicFormSmoothSection.linear X W 1) hforms
    rw [map_add] at h
    change HolomorphicFormSmoothSection.form X (O ⊓ D.openComplement) 1
      (coordinateForm D d O hd j) =
        HolomorphicFormSmoothSection.form X (O ⊓ D.openComplement) 1 (coordinateForm D c O hc i) +
          HolomorphicFormSmoothSection.form X (O ⊓ D.openComplement) 1
            (formRestrict X (show (W : Set X.space) ⊆ O from Set.inter_subset_left) 1 b) at h
    rw [coordinateForm_smooth D d O hd j,coordinateForm_smooth D c O hc i,holo_restrict] at h
    exact h

end CodexSmoothDlogChartChangeProof

namespace CodexSmoothLogChartTransferProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open CodexSmoothLogRestrictionProof CodexSmoothLogExpressionRestrictionProof CodexSmoothLogOrdinaryRightProof
variable {X : AnalyticManifold}
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem transfer (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c d : AdaptedChart D.component x) {V : Opens X.space}
    {hV : (V : Set X.space) ⊆ d.chart.val.source} {p m : ℕ}
    (a : SmoothLogExpression D d V hV p m) :
    ∃ O : Opens X.space, x ∈ O ∧
      ∃ hc : (O : Set X.space) ⊆ c.chart.val.source,
      ∃ _hd : (O : Set X.space) ⊆ d.chart.val.source,
      ∃ b : SmoothLogExpression D c (V ⊓ O) (fun _y hy => hc hy.2) p m,
        b.evaluate = smoothRestrict X (inf_le_inf inf_le_left le_rfl) p a.evaluate := by
  induction a with
  | ordinary p a =>
    let O : Opens X.space := ⟨c.chart.val.source,c.chart.val.open_source⟩ ⊓
      ⟨d.chart.val.source,d.chart.val.open_source⟩
    refine ⟨O,⟨c.contains,d.contains⟩,Set.inter_subset_left,Set.inter_subset_right,
      .ordinary p (smoothRestrict X inf_le_left p a),?_⟩
    dsimp only [SmoothLogExpression.evaluate]
    rw [restrict_comp,restrict_comp]
  | add a a' ha ha' =>
    obtain ⟨O,hx,hc,hd,b,hb⟩ := ha
    obtain ⟨O',hx',hc',hd',b',hb'⟩ := ha'
    let U := O ⊓ O'
    have h1 : V ⊓ U ≤ V ⊓ O := fun y hy => ⟨hy.1,hy.2.1⟩
    have h2 : V ⊓ U ≤ V ⊓ O' := fun y hy => ⟨hy.1,hy.2.2⟩
    refine ⟨U,⟨hx,hx'⟩,(fun y hy => hc hy.1),(fun y hy => hd hy.1),
      .add (restrict D b h1) (restrict D b' h2),?_⟩
    dsimp only [SmoothLogExpression.evaluate]
    rw [restrict_evaluate,restrict_evaluate,hb,hb',restrict_comp,restrict_comp,map_add]
  | scale r a ha =>
    obtain ⟨O,hx,hc,hd,b,hb⟩ := ha
    refine ⟨O,hx,hc,hd,.scale r b,?_⟩
    dsimp only [SmoothLogExpression.evaluate]
    rw [hb,map_smul]
  | increase a ha =>
    obtain ⟨O,hx,hc,hd,b,hb⟩ := ha
    exact ⟨O,hx,hc,hd,.increase b,hb⟩
  | @logFactor p m j a ha =>
    obtain ⟨O,hx,hc,hd,b,hb⟩ := ha
    obtain ⟨O',hx',hc',hd',β,k,hβ⟩ := CodexSmoothDlogChartChangeProof.branch_regular D c d j
    let U := O ⊓ O'
    let W := V ⊓ U
    have hWO : W ≤ V ⊓ O := fun y hy => ⟨hy.1,hy.2.1⟩
    have hWV : W ≤ V := inf_le_left
    have hWO' : W ≤ O' := fun y hy => hy.2.2
    have hWc : (W : Set X.space) ⊆ c.chart.val.source := fun y hy => hc hy.2.1
    have hWd : (W : Set X.space) ⊆ d.chart.val.source := fun y hy => hV hy.1
    let rE : SmoothLogExpression D c W hWc p m := restrict D b hWO
    let β' : SmoothForms X W 1 := smoothRestrict X hWO' 1 β
    have hrE : rE.evaluate = smoothRestrict X (inf_le_inf hWV le_rfl) p a.evaluate := by
      dsimp only [rE]
      rw [restrict_evaluate,hb,restrict_comp]
    have hdelta : smoothDlog D d W hWd j = match k with
        | none => smoothRestrict X inf_le_left 1 β'
        | some i => smoothDlog D c W hWc i + smoothRestrict X inf_le_left 1 β' := by
      have h := congrArg (smoothRestrict X (inf_le_inf hWO' le_rfl) 1) hβ
      cases k with
      | none =>
        dsimp only at h ⊢
        rw [dlog_restrict D d hd' hWO',restrict_comp] at h
        dsimp only [β']
        rw [restrict_comp]
        exact h
      | some i =>
        dsimp only at h ⊢
        rw [dlog_restrict D d hd' hWO',map_add,dlog_restrict D c hc' hWO',restrict_comp] at h
        dsimp only [β']
        rw [restrict_comp]
        exact h
    refine ⟨U,⟨hx,hx'⟩,(fun y hy => hc hy.1),(fun y hy => hd hy.1),?_⟩
    cases k with
    | none =>
      refine ⟨.increase (regularRight D rE β'),?_⟩
      change (regularRight D rE β').evaluate =
        smoothRestrict X (inf_le_inf hWV le_rfl) (p+1)
          (smoothWedge X _ a.evaluate (smoothDlog D d V hV j))
      rw [regularRight_evaluate,wedge_restrict,dlog_restrict D d hV hWV,← hrE,hdelta]
    | some i =>
      refine ⟨.add (.logFactor i rE) (.increase (regularRight D rE β')),?_⟩
      change smoothWedge X _ rE.evaluate (smoothDlog D c W hWc i) +
          (regularRight D rE β').evaluate =
        smoothRestrict X (inf_le_inf hWV le_rfl) (p+1)
          (smoothWedge X _ a.evaluate (smoothDlog D d V hV j))
      rw [regularRight_evaluate,wedge_restrict,dlog_restrict D d hV hWV,← hrE,hdelta]
      exact (CodexSmoothWedgeOperationsProof.add_right _ _ _ _).symm

end CodexSmoothLogChartTransferProof

namespace CodexSmoothLogAddClosureProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open CodexSmoothLogRestrictionProof CodexSmoothLogExpressionRestrictionProof
variable {X : AnalyticManifold}

private theorem add (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ) (m : ℤ)
    {a b : SmoothForms X (V ⊓ D.openComplement) p}
    (ha : SmoothLogWeightMembership D V p m a)
    (hb : SmoothLogWeightMembership D V p m b) :
    SmoothLogWeightMembership D V p m (a+b) := by
  classical
  rw [SmoothLogWeightMembership] at ha hb ⊢
  split_ifs at ha hb ⊢ with hm
  · rw [ha,hb,add_zero]
  intro x hx
  obtain ⟨c,O,hO,hxO,hC,e,he⟩ := ha x hx
  obtain ⟨d,O',hO',hxO',hD,e',he'⟩ := hb x hx
  obtain ⟨T,hxT,hTc,hTd,e'',he''⟩ := CodexSmoothLogChartTransferProof.transfer D c d e'
  let U := (O ⊓ O') ⊓ T
  have h1 : U ≤ O := fun y hy => hy.1.1
  have h2 : U ≤ O' ⊓ T := fun y hy => ⟨hy.1.2,hy.2⟩
  have hUV : U ≤ V := le_trans h1 hO
  have hUc : (U : Set X.space) ⊆ c.chart.val.source := fun y hy => hC hy.1.1
  let aE : SmoothLogExpression D c U hUc p m.toNat := restrict D e h1
  let bE : SmoothLogExpression D c U hUc p m.toNat := restrict D e'' h2
  have haE : aE.evaluate = smoothRestrict X (inf_le_inf hUV le_rfl) p a := by
    dsimp only [aE]
    rw [restrict_evaluate,← he,restrict_comp]
  have hbE : bE.evaluate = smoothRestrict X (inf_le_inf hUV le_rfl) p b := by
    dsimp only [bE]
    rw [restrict_evaluate,he'',restrict_comp,← he',restrict_comp]
  refine ⟨c,U,hUV,⟨⟨hxO,hxO'⟩,hxT⟩,hUc,.add aE bE,?_⟩
  change smoothRestrict X (inf_le_inf hUV le_rfl) p (a+b) = aE.evaluate + bE.evaluate
  rw [map_add,haE,hbE]

end CodexSmoothLogAddClosureProof

end CodexSmoothLogClosureProofs

section CodexSmoothDifferentialClosure

namespace CodexSmoothDlogClosedProof
open scoped Manifold ContDiff Bundle Topology
open Bundle FiberBundle Filter
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open CodexSmoothDlogHolomorphicProof CodexSmoothDlogChartChangeProof
variable {X : AnalyticManifold}
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem coordinate_ne (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Opens X.space) (i : Fin c.branches)
    (z : Coordinates X) (hz : z ∈ chartDomain X (V ⊓ D.openComplement) c.chart) :
    z (Fin.castLE c.branches_le i) ≠ 0 := by
  intro hi
  have hy : c.chart.val.symm z ∈ D.component (c.label i) :=
    (c.component_equation (c.label i) _ (c.chart.val.map_target hz.1)).2
      ⟨i,rfl,by simpa only [c.chart.val.right_inv hz.1] using hi⟩
  exact (interior_subset hz.2).2 (Set.mem_iUnion.2 ⟨c.label i,hy⟩)

private theorem coordinate_closed (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) (i : Fin c.branches) :
    formDerivative X ((V ⊓ D.openComplement : Opens X.space) : Set X.space) 1
      (coordinateForm D c V hV i) = 0 := by
  classical
  apply chart_ext (V := V ⊓ D.openComplement) (p := 2) c.chart
    (fun y hy => hV hy.1)
  intro z hz
  change (if z ∈ chartDomain X ((V ⊓ D.openComplement : Opens X.space) : Set X.space) c.chart then
    extDeriv ((coordinateForm D c V hV i).val c.chart) z else 0) = 0
  rw [if_pos hz]
  have he : (coordinateForm D c V hV i).val c.chart =ᶠ[nhds z]
      dlogCoordinate X (Fin.castLE c.branches_le i) := by
    filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz]
      with w hw
    exact coordinate_formula D c V hV i w hw
  rw [he.extDeriv_eq]
  let l : Coordinates X →L[ℂ] ℂ := ContinuousLinearMap.proj (Fin.castLE c.branches_le i)
  have hf : dlogCoordinate X (Fin.castLE c.branches_le i) =
      (fun w => (l w)⁻¹ • RightWedgeAlternatize.one l) := by
    funext w
    ext v
    rfl
  rw [hf]
  exact ComplexDlogClosed.inverse_one l z (coordinate_ne D c V i z hz)

private theorem smooth_closed (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) (i : Fin c.branches) :
    smoothD X (V ⊓ D.openComplement) 1 (smoothDlog D c V hV i) = 0 := by
  rw [← coordinateForm_smooth D c V hV i]
  change complexExteriorDerivative (𝓘(ℝ,Coordinates X))
    (HolomorphicFormSmoothSection.form X (V ⊓ D.openComplement) 1
      (coordinateForm D c V hV i)) = 0
  rw [HolomorphicSmoothDifferentialProbe.differential,coordinate_closed D c V hV i]
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [CodexSmoothFormLocalOperationsProof.holo_value]
  rfl

end CodexSmoothDlogClosedProof

namespace CodexSmoothLogExpressionDifferentialProof
open scoped Manifold ContDiff Bundle Topology
open Bundle FiberBundle Filter
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
  {c : AdaptedChart D.component x} {V : Opens X.space}
  {hV : (V : Set X.space) ⊆ c.chart.val.source}

private def derivative : ∀ {p m}, SmoothLogExpression D c V hV p m →
    SmoothLogExpression D c V hV (p+1) m
  | _,_,.ordinary p a => .ordinary (p+1) (smoothD X V p a)
  | _,_,.add a b => .add (derivative a) (derivative b)
  | _,_,.scale r a => .scale r (derivative a)
  | _,_,.logFactor i a => .logFactor i (derivative a)
  | _,_,.increase a => .increase (derivative a)

private theorem derivative_evaluate {p m : ℕ} (a : SmoothLogExpression D c V hV p m) :
    (derivative a).evaluate = smoothD X (V ⊓ D.openComplement) p a.evaluate := by
  induction a with
  | ordinary p a =>
    exact (CodexSmoothLogRestrictionProof.differential_restrict inf_le_left p a).symm
  | add a b ha hb =>
    change (derivative a).evaluate + (derivative b).evaluate = _
    rw [ha,hb]
    exact (map_add (smoothD X (V ⊓ D.openComplement) _) a.evaluate b.evaluate).symm
  | scale r a ha =>
    change r • (derivative a).evaluate = _
    rw [ha]
    exact (map_smul (smoothD X (V ⊓ D.openComplement) _) r a.evaluate).symm
  | increase a ha => exact ha
  | logFactor i a ha =>
    change smoothWedge X _ (derivative a).evaluate (smoothDlog D c V hV i) = _
    rw [ha]
    exact (CodexSmoothClosedWedgeProof.differential_right_closed _ a.evaluate
      (smoothDlog D c V hV i) (CodexSmoothDlogClosedProof.smooth_closed D c V hV i)).symm

private theorem membership_derivative (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (p : ℕ) (m : ℤ) {a : SmoothForms X (V ⊓ D.openComplement) p}
    (ha : SmoothLogWeightMembership D V p m a) :
    SmoothLogWeightMembership D V (p+1) m (smoothD X (V ⊓ D.openComplement) p a) := by
  rw [SmoothLogWeightMembership] at ha ⊢
  split_ifs at ha ⊢ with hm
  · rw [ha,map_zero]
  intro x hx
  obtain ⟨c,O,hO,hxO,hC,e,he⟩ := ha x hx
  refine ⟨c,O,hO,hxO,hC,derivative e,?_⟩
  rw [derivative_evaluate,← he]
  exact (CodexSmoothLogRestrictionProof.differential_restrict (inf_le_inf hO le_rfl) p a).symm

end CodexSmoothLogExpressionDifferentialProof

namespace CodexSmoothLogWeightOrderProof
open scoped Manifold ContDiff Bundle Topology
open Bundle FiberBundle Filter
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold}

private def raise {D : SimpleNormalCrossingDivisor X} {x : X.space}
    {c : AdaptedChart D.component x} {V : Opens X.space}
    {hV : (V : Set X.space) ⊆ c.chart.val.source} {p m : ℕ}
    (a : SmoothLogExpression D c V hV p m) :
    ∀ n : ℕ, SmoothLogExpression D c V hV p (m+n)
  | 0 => a
  | n+1 => .increase (raise a n)

private theorem raise_evaluate {D : SimpleNormalCrossingDivisor X} {x : X.space}
    {c : AdaptedChart D.component x} {V : Opens X.space}
    {hV : (V : Set X.space) ⊆ c.chart.val.source} {p m : ℕ}
    (a : SmoothLogExpression D c V hV p m) (n : ℕ) :
    (raise a n).evaluate = a.evaluate := by
  induction n with
  | zero => rfl
  | succ n hn => exact hn

private theorem zero (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ) (m : ℤ) :
    SmoothLogWeightMembership D V p m 0 := by
  classical
  rw [SmoothLogWeightMembership]
  split_ifs with hm
  · rfl
  intro x hx
  let c := Classical.choice (D.adapted x)
  let O : Opens X.space := V ⊓ ⟨c.chart.val.source,c.chart.val.open_source⟩
  have hO : O ≤ V := inf_le_left
  have hC : (O : Set X.space) ⊆ c.chart.val.source := Set.inter_subset_right
  refine ⟨c,O,hO,⟨hx,c.contains⟩,hC,?_⟩
  have he : ∀ n : ℕ, ∃ e : SmoothLogExpression D c O hC p n, e.evaluate = 0 := by
    intro n
    induction n with
    | zero => exact ⟨.ordinary p 0,map_zero (smoothRestrict X inf_le_left p)⟩
    | succ n ih =>
      obtain ⟨e,he⟩ := ih
      exact ⟨.increase e,he⟩
  obtain ⟨e,he⟩ := he m.toNat
  exact ⟨e,(map_zero (smoothRestrict X (inf_le_inf hO le_rfl) p)).trans he.symm⟩

private theorem smul (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ) (m : ℤ)
    (r : ℂ) {a : SmoothForms X (V ⊓ D.openComplement) p}
    (ha : SmoothLogWeightMembership D V p m a) :
    SmoothLogWeightMembership D V p m (r • a) := by
  rw [SmoothLogWeightMembership] at ha ⊢
  split_ifs at ha ⊢ with hm
  · rw [ha,smul_zero]
  intro x hx
  obtain ⟨c,O,hO,hxO,hC,e,he⟩ := ha x hx
  refine ⟨c,O,hO,hxO,hC,.scale r e,?_⟩
  change smoothRestrict X (inf_le_inf hO le_rfl) p (r • a) = r • e.evaluate
  rw [map_smul,he]

private theorem membership_mono (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    {m n : ℤ} (h : m ≤ n) {a : SmoothForms X (V ⊓ D.openComplement) p}
    (ha : SmoothLogWeightMembership D V p m a) : SmoothLogWeightMembership D V p n a := by
  by_cases hm : m < 0
  · rw [SmoothLogWeightMembership,if_pos hm] at ha
    rw [ha]
    exact zero D V p n
  have hn : ¬ n < 0 := by omega
  rw [SmoothLogWeightMembership,if_neg hm] at ha
  rw [SmoothLogWeightMembership,if_neg hn]
  intro x hx
  obtain ⟨c,O,hO,hxO,hC,e,he⟩ := ha x hx
  have hnat : m.toNat ≤ n.toNat := Int.toNat_le_toNat h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hnat
  have ee : ∃ f : SmoothLogExpression D c O hC p n.toNat, f.evaluate = e.evaluate := by
    rw [hk]
    exact ⟨raise e k,raise_evaluate e k⟩
  obtain ⟨f,hf⟩ := ee
  exact ⟨c,O,hO,hxO,hC,f,he.trans hf.symm⟩

end CodexSmoothLogWeightOrderProof

end CodexSmoothDifferentialClosure

def smoothLogSubmodule {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) :
    Submodule ℂ (SmoothForms X (V ⊓ D.openComplement) p) where
  carrier := {a | SmoothLogWeightMembership D V p p a}
  zero_mem' := by
    change SmoothLogWeightMembership D V p (p : ℤ) 0
    rw [SmoothLogWeightMembership,if_neg (not_lt_of_ge (Int.natCast_nonneg p))]
    intro x hx
    let c := Classical.choice (D.adapted x)
    let O : Opens X.space := V ⊓ ⟨c.chart.val.source,c.chart.val.open_source⟩
    have hO : O ≤ V := inf_le_left
    have hC : (O : Set X.space) ⊆ c.chart.val.source := Set.inter_subset_right
    refine ⟨c,O,hO,⟨hx,c.contains⟩,hC,?_⟩
    have he : ∀ n : ℕ, ∃ e : SmoothLogExpression D c O hC p n, e.evaluate = 0 := by
      intro n
      induction n with
      | zero => exact ⟨.ordinary p 0,map_zero (smoothRestrict X inf_le_left p)⟩
      | succ n ih =>
        obtain ⟨e,he⟩ := ih
        exact ⟨.increase e,he⟩
    obtain ⟨e,he⟩ := he (Int.toNat (p : ℤ))
    exact ⟨e,(map_zero (smoothRestrict X (inf_le_inf hO le_rfl) p)).trans he.symm⟩
  add_mem' := by
    intro a b ha hb
    exact CodexSmoothLogAddClosureProof.add D V p p ha hb
  smul_mem' := by
    intro r a ha
    change SmoothLogWeightMembership D V p (p : ℤ) (r • a)
    change SmoothLogWeightMembership D V p (p : ℤ) a at ha
    rw [SmoothLogWeightMembership,if_neg (not_lt_of_ge (Int.natCast_nonneg p))] at ha ⊢
    intro x hx
    obtain ⟨c,O,hO,hxO,hC,e,he⟩ := ha x hx
    refine ⟨c,O,hO,hxO,hC,.scale r e,?_⟩
    change smoothRestrict X (inf_le_inf hO le_rfl) p (r • a) = r • e.evaluate
    rw [map_smul,he]

abbrev SmoothLogForm {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) : Type := ↥(smoothLogSubmodule D V p)

instance smoothLogAddCommGroup {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) : AddCommGroup (SmoothLogForm D V p) :=
  Module.addCommMonoidToAddCommGroup ℂ

def smoothLogD {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) :
    SmoothLogForm D V p →ₗ[ℂ] SmoothLogForm D V (p+1) where
  toFun a := ⟨smoothD X (V ⊓ D.openComplement) p a.val, by
    exact CodexSmoothLogWeightOrderProof.membership_mono D V (p+1)
      (m := (p : ℤ)) (n := ((p+1 : ℕ) : ℤ)) (by omega)
      (CodexSmoothLogExpressionDifferentialProof.membership_derivative D V p p a.property)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add (smoothD X (V ⊓ D.openComplement) p) a.val b.val
  map_smul' := by
    intro r a
    apply Subtype.ext
    exact map_smul (smoothD X (V ⊓ D.openComplement) p) r a.val

def smoothLogRestrict {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {V W : Opens X.space} (h : W ≤ V) (p : ℕ) :
    SmoothLogForm D V p →ₗ[ℂ] SmoothLogForm D W p where
  toFun a := ⟨smoothRestrict X (inf_le_inf h le_rfl) p a.val, by
    exact CodexSmoothLogExpressionRestrictionProof.membership_restrict D h p p a.property⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add (smoothRestrict X (inf_le_inf h le_rfl) p) a.val b.val
  map_smul' := by
    intro r a
    apply Subtype.ext
    exact map_smul (smoothRestrict X (inf_le_inf h le_rfl) p) r a.val

private theorem smoothD_restrict {X : AnalyticManifold} {V W : Opens X.space}
    (h : W ≤ V) (p : ℕ) :
    (smoothD X W p).comp (smoothRestrict X h p) =
      (smoothRestrict X h (p+1)).comp (smoothD X V p) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact complexExteriorDerivativeLinear_comp_pullbackLinear
    (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X)) p
    (fun x : W => (⟨x.val, h x.property⟩ : V)) (contMDiff_inclusion h)

def smoothLogPresheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    TopCat.Presheaf (ModuleCat ℂ) X.space where
  obj V := ModuleCat.of ℂ (SmoothLogForm D V.unop p)
  map f := ModuleCat.ofHom (smoothLogRestrict D (leOfHom f.unop) p)
  map_id := by
    intro V
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact complexPullback_id (𝓘(ℝ, Coordinates X)) a.val
  map_comp := by
    intro U V W f g
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact complexPullback_comp (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X))
      (𝓘(ℝ, Coordinates X))
      (fun x : ↥(W.unop ⊓ D.openComplement) =>
        (⟨x.val, (inf_le_inf (leOfHom g.unop) le_rfl) x.property⟩ : ↥(V.unop ⊓ D.openComplement)))
      (contMDiff_inclusion (inf_le_inf (leOfHom g.unop) le_rfl))
      (fun x : ↥(V.unop ⊓ D.openComplement) =>
        (⟨x.val, (inf_le_inf (leOfHom f.unop) le_rfl) x.property⟩ : ↥(U.unop ⊓ D.openComplement)))
      (contMDiff_inclusion (inf_le_inf (leOfHom f.unop) le_rfl)) a.val

def smoothLogSheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ModuleSheaf ℂ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).obj
    (smoothLogPresheaf D p)

def smoothLogDifferential {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    smoothLogSheaf D p ⟶ smoothLogSheaf D (p+1) :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
    { app := fun V => ModuleCat.ofHom (smoothLogD D V.unop p)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply Subtype.ext
        exact LinearMap.congr_fun
          (smoothD_restrict (inf_le_inf (leOfHom f.unop) le_rfl) p) a.val }

theorem smoothLogDifferential_squared {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    smoothLogDifferential D p ≫ smoothLogDifferential D (p+1) = 0 := by
  let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
    presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let H (q : ℕ) : (Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ := smoothLogPresheaf D q
  let δ (q : ℕ) : H q ⟶ H (q+1) :=
    { app := fun V => ModuleCat.ofHom (smoothLogD D V.unop q)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply Subtype.ext
        exact LinearMap.congr_fun
          (smoothD_restrict (inf_le_inf (leOfHom f.unop) le_rfl) q) a.val }
  change F.map (δ p) ≫ F.map (δ (p+1)) = 0
  rw [← F.map_comp]
  have h : δ p ≫ δ (p+1) = (0 : H p ⟶ H (p+1+1)) := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun (smoothD_squared X (V.unop ⊓ D.openComplement) p) a.val
  rw [h]
  exact F.map_zero _ _

def smoothLogDeRhamNat {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex (ModuleSheaf ℂ X.space) ℕ :=
  CochainComplex.of (smoothLogSheaf D) (smoothLogDifferential D)
    (smoothLogDifferential_squared D)

def smoothLogDeRham {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex (ModuleSheaf ℂ X.space) ℤ := extendNat (smoothLogDeRhamNat D)

theorem smoothLog_bounded {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    ∃ n : ℤ, (smoothLogDeRham D).IsStrictlyGE n := by
  exact ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
    ((smoothLogDeRhamNat D).extend ComplexShape.embeddingUpNat) 0)⟩

def smoothLogPlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨smoothLogDeRham D, smoothLog_bounded D⟩

def selectedAtlasChart (X : AnalyticManifold) (x : X.space) : Chart X :=
  ⟨Classical.choose (X.covers x), (Classical.choose_spec (X.covers x)).1⟩

/-- Actual tangent coordinates of the selected atlas chart, using the existing
native tangent-bundle trivialization; a tangent fibre is not assigned an extra norm. -/
def tangentCoordinateMap (X : AnalyticManifold) (V : Opens X.space) (y : V) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    TangentSpace (𝓘(ℝ, Coordinates X)) y →L[ℝ] Coordinates X := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact (trivializationAt (Coordinates X) (TangentSpace (𝓘(ℝ, Coordinates X))) y).continuousLinearMapAt ℝ y

/-- The holomorphic-to-smooth inclusion is specified on every tangent tuple,
so the following existence statement cannot be satisfied by an arbitrary linear map. -/
theorem exists_holomorphicToSmooth (X : AnalyticManifold) (V : Opens X.space) (p : ℕ) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ∃ L : HolomorphicForm X V p →ₗ[ℂ] SmoothForms X V p,
      ∀ a (y : V) (v : Fin p → TangentSpace (𝓘(ℝ, Coordinates X)) y),
        L a y v =
          a.val (selectedAtlasChart X y.val) ((selectedAtlasChart X y.val).val y.val)
            (fun j => tangentCoordinateMap X V y (v j)) := by
  exact CodexAIGC.HolomorphicFormSmoothSection.exists_map X V p

def holomorphicToSmooth (X : AnalyticManifold) (V : Opens X.space) (p : ℕ) :
    HolomorphicForm X V p →ₗ[ℂ] SmoothForms X V p :=
  Classical.choose (exists_holomorphicToSmooth X V p)

namespace CodexHolomorphicLogInclusion70
open CodexSmoothFormLocalOperationsProof CodexSmoothDlogHolomorphicProof
open CodexSmoothDlogChartChangeProof
variable {X : AnalyticManifold}
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem chosen_eq (V : Opens X.space) (p : ℕ) (a : HolomorphicForm X V p) :
    holomorphicToSmooth X V p a = HolomorphicFormSmoothSection.form X V p a := by
  apply ContMDiffSection.ext
  intro y
  ext v
  exact Classical.choose_spec (exists_holomorphicToSmooth X V p) a y v

private theorem chosen_restrict {V W : Opens X.space} (h : W ≤ V) (p : ℕ)
    (a : HolomorphicForm X V p) :
    holomorphicToSmooth X W p (formRestrict X h p a) =
      smoothRestrict X h p (holomorphicToSmooth X V p a) := by
  rw [chosen_eq,chosen_eq,holo_restrict]

private theorem chosen_differential (V : Opens X.space) (p : ℕ)
    (a : HolomorphicForm X V p) :
    smoothD X V p (holomorphicToSmooth X V p a) =
      holomorphicToSmooth X V (p+1) (formDerivative X V p a) := by
  rw [chosen_eq,chosen_eq]
  exact HolomorphicSmoothDifferentialProbe.differential X V p a

private def realize (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) :
    ∀ {p m}, LocalLogExpression c (V : Set X.space) p m →
      HolomorphicForm X (V ⊓ D.openComplement) p
  | _,_,.ordinary p a => formRestrict X (show (V ⊓ D.openComplement : Opens X.space) ≤ V from inf_le_left) p a
  | _,_,.add a b => realize D c V hV a + realize D c V hV b
  | _,_,.scale r a => r • realize D c V hV a
  | _,_,.logFactor i a => HolomorphicChartOperations.wedge
      (realize D c V hV a) (coordinateForm D c V hV i)
  | _,_,.increase a => realize D c V hV a

private theorem realize_formula (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) {p m : ℕ}
    (a : LocalLogExpression c (V : Set X.space) p m) (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ⊓ D.openComplement) c.chart) :
    (realize D c V hV a).val c.chart z = a.evaluate z := by
  induction a with
  | ordinary p a =>
    change (if z ∈ chartDomain X (V ⊓ D.openComplement) c.chart then a.val c.chart z else 0) = _
    rw [if_pos hz]
    rfl
  | add a b ha hb =>
    change (realize D c V hV a).val c.chart z + (realize D c V hV b).val c.chart z = _
    rw [ha,hb]
    rfl
  | scale r a ha =>
    change r • (realize D c V hV a).val c.chart z = _
    rw [ha]
    rfl
  | logFactor i a ha =>
    change localWedge X ((realize D c V hV a).val c.chart z)
      ((coordinateForm D c V hV i).val c.chart z) = _
    rw [ha,coordinate_formula D c V hV i z hz]
    rfl
  | increase a ha => exact ha

private def smoothExpression (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) :
    ∀ {p m}, LocalLogExpression c (V : Set X.space) p m → SmoothLogExpression D c V hV p m
  | _,_,.ordinary p a => .ordinary p (HolomorphicFormSmoothSection.form X V p a)
  | _,_,.add a b => .add (smoothExpression D c V hV a) (smoothExpression D c V hV b)
  | _,_,.scale r a => .scale r (smoothExpression D c V hV a)
  | _,_,.logFactor i a => .logFactor i (smoothExpression D c V hV a)
  | _,_,.increase a => .increase (smoothExpression D c V hV a)

private theorem realize_smooth (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) {p m : ℕ}
    (a : LocalLogExpression c (V : Set X.space) p m) :
    HolomorphicFormSmoothSection.form X (V ⊓ D.openComplement) p (realize D c V hV a) =
      (smoothExpression D c V hV a).evaluate := by
  induction a with
  | ordinary p a => exact holo_restrict inf_le_left p a
  | @add p m a b ha hb =>
    change HolomorphicFormSmoothSection.linear X (V ⊓ D.openComplement) p
      (realize D c V hV a + realize D c V hV b) = _
    rw [map_add]
    change HolomorphicFormSmoothSection.form X (V ⊓ D.openComplement) p (realize D c V hV a) +
      HolomorphicFormSmoothSection.form X (V ⊓ D.openComplement) p (realize D c V hV b) = _
    rw [ha,hb]
    rfl
  | @scale p m r a ha =>
    change HolomorphicFormSmoothSection.linear X (V ⊓ D.openComplement) p
      (r • realize D c V hV a) = _
    rw [map_smul]
    change r • HolomorphicFormSmoothSection.form X (V ⊓ D.openComplement) p (realize D c V hV a) = _
    rw [ha]
    rfl
  | logFactor i a ha =>
    dsimp only [realize,smoothExpression,SmoothLogExpression.evaluate]
    rw [holo_wedge,ha,coordinateForm_smooth]
  | increase a ha => exact ha

private theorem membership (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) (a : LogarithmicForm D V p) :
    SmoothLogWeightMembership D V p p (holomorphicToSmooth X (V ⊓ D.openComplement) p a.val) := by
  have ha := logarithmic_local_generation D V p a
  have hp : ¬ (p : ℤ) < 0 := by omega
  simp only [LogWeightMembership,hp,if_false,Int.toNat_natCast] at ha
  simp only [SmoothLogWeightMembership,hp,if_false,Int.toNat_natCast]
  intro x hx
  obtain ⟨c,O,hxO,hC,e,he⟩ := ha x hx
  let U : Opens X.space := V ⊓ O
  have hUC : (U : Set X.space) ⊆ c.chart.val.source := fun _ hy => hC hy.2
  refine ⟨c,U,inf_le_left,⟨hx,hxO⟩,hUC,smoothExpression D c U hUC e,?_⟩
  rw [chosen_eq,← holo_restrict,← realize_smooth]
  congr 1
  have hUopen : ((U ⊓ D.openComplement : Opens X.space) : Set X.space) ⊆ c.chart.val.source :=
    fun _ hy => hUC hy.1
  apply chart_ext (V := U ⊓ D.openComplement) c.chart hUopen
  intro z hz
  rw [realize_formula D c U hUC e z hz]
  change (if z ∈ chartDomain X (U ⊓ D.openComplement) c.chart then a.val.val c.chart z else 0) = _
  split_ifs with h
  · exact he z h
  · exact (h hz).elim

end CodexHolomorphicLogInclusion70


def logToSmoothSections {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) : LogarithmicForm D V p →ₗ[ℂ] SmoothLogForm D V p where
  toFun a := ⟨holomorphicToSmooth X (V ⊓ D.openComplement) p a.val, by exact CodexHolomorphicLogInclusion70.membership D V p a⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add (holomorphicToSmooth X (V ⊓ D.openComplement) p) a.val b.val
  map_smul' := by
    intro r a
    apply Subtype.ext
    exact map_smul (holomorphicToSmooth X (V ⊓ D.openComplement) p) r a.val

def logToSmoothNat {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    logarithmicDeRhamNat D ⟶ smoothLogDeRhamNat D :=
  CochainComplex.ofHom (fun p =>
    (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
      { app := fun V => ModuleCat.ofHom (logToSmoothSections D V.unop p)
        naturality := by
          intro V W f
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          apply Subtype.ext
          exact CodexHolomorphicLogInclusion70.chosen_restrict
            (inf_le_inf (leOfHom f.unop) le_rfl) p a.val }) (by
      intro p
      let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
        presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
      simp only [smoothLogDeRhamNat, logarithmicDeRhamNat, CochainComplex.of_d,
        smoothLogDifferential, logDifferential]
      change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
      rw [← F.map_comp,← F.map_comp]
      apply congrArg F.map
      apply NatTrans.ext
      funext V
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      exact CodexHolomorphicLogInclusion70.chosen_differential
        (V.unop ⊓ D.openComplement) p a.val)

def logToSmooth {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    logarithmicDeRham D ⟶ smoothLogDeRham D :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf ℂ X.space)).map
    (logToSmoothNat D)

/-- Remark 4.4: the natural holomorphic-to-smooth logarithmic inclusion
is a genuine quasi-isomorphism, not an input property of the smooth complex. -/
theorem remark_4_4_comparison {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (logToSmooth D) := by sorry

def smoothWeightSubmodule {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) (m : ℤ) : Submodule ℂ (SmoothLogForm D V p) where
  carrier := {a | SmoothLogWeightMembership D V p m a.val}
  zero_mem' := by
    exact CodexSmoothLogWeightOrderProof.zero D V p m
  add_mem' := by
    intro a b ha hb
    exact CodexSmoothLogAddClosureProof.add D V p m ha hb
  smul_mem' := by
    intro r a ha
    exact CodexSmoothLogWeightOrderProof.smul D V p m r ha

/-- The actual global smooth complex, using the existing native section functor. -/
def smoothLogGlobal {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of ℂ (SmoothLogForm D ⊤ p))
    (fun p => ModuleCat.ofHom (smoothLogD D ⊤ p)) (by
      intro p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      exact LinearMap.congr_fun (smoothD_squared X (⊤ ⊓ D.openComplement) p) a.val)

def smoothRelativeCycles {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p : ℕ) (m : ℤ) : Submodule ℂ (SmoothLogForm D ⊤ p) :=
  smoothWeightSubmodule D ⊤ p m ⊓
    (smoothWeightSubmodule D ⊤ (p+1) (m-1)).comap (smoothLogD D ⊤ p)

def smoothRelativeBoundaries {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p : ℕ) (m : ℤ) : Submodule ℂ (SmoothLogForm D ⊤ (p+1)) :=
  (smoothWeightSubmodule D ⊤ p m).map (smoothLogD D ⊤ p) ⊔
    smoothWeightSubmodule D ⊤ (p+1) (m-1)

section CodexSmoothRelativeBoundaryClosure

namespace CodexSmoothRelativeBoundariesProof
open scoped Manifold ContDiff Bundle Topology
open Bundle FiberBundle Filter
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold}

private theorem weight_mono (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    {m n : ℤ} (h : m ≤ n) : smoothWeightSubmodule D V p m ≤ smoothWeightSubmodule D V p n := by
  intro a ha
  exact CodexSmoothLogWeightOrderProof.membership_mono D V p h ha

private theorem differential_stable (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (m : ℤ) {a : SmoothLogForm D V p} (ha : a ∈ smoothWeightSubmodule D V p m) :
    smoothLogD D V p a ∈ smoothWeightSubmodule D V (p+1) m := by
  change SmoothLogWeightMembership D V (p+1) m (smoothD X (V ⊓ D.openComplement) p a.val)
  exact CodexSmoothLogExpressionDifferentialProof.membership_derivative D V p m ha

private theorem squared (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (a : SmoothLogForm D V p) :
    smoothLogD D V (p+1) (smoothLogD D V p a) = 0 := by
  apply Subtype.ext
  exact LinearMap.congr_fun (smoothD_squared X (V ⊓ D.openComplement) p) a.val

private theorem boundaries_le_cycles (D : SimpleNormalCrossingDivisor X) (p : ℕ) (m : ℤ) :
    smoothRelativeBoundaries D p m ≤ smoothRelativeCycles D (p+1) m := by
  change (smoothWeightSubmodule D ⊤ p m).map (smoothLogD D ⊤ p) ⊔
      smoothWeightSubmodule D ⊤ (p+1) (m-1) ≤
    smoothWeightSubmodule D ⊤ (p+1) m ⊓
      (smoothWeightSubmodule D ⊤ (p+1+1) (m-1)).comap (smoothLogD D ⊤ (p+1))
  apply sup_le
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hb
    refine ⟨differential_stable D ⊤ p m ha,?_⟩
    change smoothLogD D ⊤ (p+1) (smoothLogD D ⊤ p a) ∈
      smoothWeightSubmodule D ⊤ (p+1+1) (m-1)
    rw [squared]
    exact (smoothWeightSubmodule D ⊤ (p+1+1) (m-1)).zero_mem
  · intro a ha
    refine ⟨weight_mono D ⊤ (p+1) (by omega) ha,?_⟩
    exact differential_stable D ⊤ (p+1) (m-1) ha

/-- The weight subspaces are increasing before extension to integer degrees. -/
theorem weight_mono_nat (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    {m n : ℤ} (h : m ≤ n) : smoothWeightSubmodule D V p m ≤ smoothWeightSubmodule D V p n :=
  weight_mono D V p h

/-- Exterior differentiation preserves the original smooth weight subspaces. -/
theorem differential_stable_nat (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (p : ℕ) (m : ℤ) {a : SmoothLogForm D V p} (ha : a ∈ smoothWeightSubmodule D V p m) :
    smoothLogD D V p a ∈ smoothWeightSubmodule D V (p+1) m :=
  differential_stable D V p m ha

/-- Every smooth logarithmic form in degree p belongs to weight p. -/
theorem weight_top (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (m : ℤ) (h : (p : ℤ) ≤ m) : smoothWeightSubmodule D V p m = ⊤ := by
  apply top_unique
  intro a _
  exact weight_mono D V p h a.property

/-- Negative weights contain only the zero smooth form. -/
theorem weight_bot (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (m : ℤ) (h : m < 0) : smoothWeightSubmodule D V p m = ⊥ := by
  apply bot_unique
  intro a ha
  change SmoothLogWeightMembership D V p m a.val at ha
  simp only [SmoothLogWeightMembership, if_pos h] at ha
  exact (Submodule.mem_bot ℂ).2 (Subtype.ext ha)

end CodexSmoothRelativeBoundariesProof

end CodexSmoothRelativeBoundaryClosure

theorem smoothRelativeBoundaries_le_cycles {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) (m : ℤ) :
    smoothRelativeBoundaries D p m ≤ smoothRelativeCycles D (p+1) m := by
  exact CodexSmoothRelativeBoundariesProof.boundaries_le_cycles D p m

abbrev smoothGradedQuotientCohomology {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) (m : ℤ) : Type :=
  smoothRelativeCycles D (p+1) m ⧸
    (smoothRelativeBoundaries D p m).comap (smoothRelativeCycles D (p+1) m).subtype

theorem gradedLog_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℤ) :
    ∃ n : ℤ, ((logWeight D).graded m).IsStrictlyGE n := by
  obtain ⟨n, hn⟩ := logarithmicDeRham_bounded D
  letI := hn
  exact ⟨n, graded_isStrictlyGE
    { complex := logarithmicDeRham D
      boundedBelow := logarithmicDeRham_bounded D
      weight := logWeight D } m n⟩

def gradedLogPlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℤ) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨(logWeight D).graded m, gradedLog_bounded D m⟩

/-- Remark 4.4's displayed numerator/denominator formula, in all positive degrees.
Degree zero has the same cycles and only the W_(m-1) denominator. -/
theorem remark_4_4_graded_formula {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) (m : ℤ) :
    Nonempty (hypercohomology ℂ X.space (gradedLogPlus D m) (p+1) ≃ₗ[ℂ]
      smoothGradedQuotientCohomology D p m) := by sorry

def smoothZeroRelativeCycles {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (m : ℤ) : Submodule ℂ (SmoothLogForm D ⊤ 0) :=
  smoothWeightSubmodule D ⊤ 0 m ⊓
    (smoothWeightSubmodule D ⊤ 1 (m-1)).comap (smoothLogD D ⊤ 0)

abbrev smoothZeroGradedCohomology {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℤ) : Type :=
  smoothZeroRelativeCycles D m ⧸
    (smoothWeightSubmodule D ⊤ 0 (m-1)).comap (smoothZeroRelativeCycles D m).subtype

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.SmoothLogZeroCycles

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem step_full (V : Opens X.space) (m : ℤ) (hm : 0 ≤ m) :
    smoothWeightSubmodule D V 0 m = ⊤ := by
  apply top_unique
  intro a _
  have ha : SmoothLogWeightMembership D V 0 0 a.val := a.property
  change SmoothLogWeightMembership D V 0 m a.val
  rw [SmoothLogWeightMembership, if_neg (by decide : ¬ (0 : ℤ) < 0)] at ha
  rw [SmoothLogWeightMembership, if_neg (not_lt_of_ge hm)]
  intro x hx
  obtain ⟨c, O, hOV, hxO, hC, e, he⟩ := ha x hx
  have lift (n : ℕ) : ∃ b : SmoothLogExpression D c O hC 0 n, b.evaluate = e.evaluate := by
    induction n with
    | zero => exact ⟨e, rfl⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨.increase b, hb⟩
  obtain ⟨b, hb⟩ := lift m.toNat
  exact ⟨c, O, hOV, hxO, hC, b, he.trans hb.symm⟩

private theorem step_zero (V : Opens X.space) (p : ℕ) (m : ℤ) (hm : m < 0) :
    smoothWeightSubmodule D V p m = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  change SmoothLogWeightMembership D V p m a.val at ha
  rw [SmoothLogWeightMembership, if_pos hm] at ha
  exact (Submodule.mem_bot ℂ).2 (Subtype.ext ha)

/-- In degree zero, all nonzero smooth logarithmic weight quotients vanish. -/
theorem subsingleton_of_ne (m : ℤ) (hm : m ≠ 0) :
    Subsingleton (smoothZeroGradedCohomology D m) := by
  by_cases hh : m < 0
  · have h : smoothZeroRelativeCycles D m = ⊥ := by
      unfold smoothZeroRelativeCycles
      rw [step_zero D ⊤ 0 m hh, bot_inf_eq]
    letI : Subsingleton (smoothZeroRelativeCycles D m) := by rw [h]; infer_instance
    infer_instance
  have h : (smoothWeightSubmodule D ⊤ 0 (m-1)).comap (smoothZeroRelativeCycles D m).subtype = ⊤ := by
    rw [step_full D ⊤ (m-1) (by omega), Submodule.comap_top]
  change Subsingleton ((smoothZeroRelativeCycles D m) ⧸ _)
  rw [h]
  infer_instance

/-- At weight zero the original smooth quotient is the kernel of the
original degree-zero smooth logarithmic differential. -/
def zeroIso : smoothZeroGradedCohomology D 0 ≃ₗ[ℂ] LinearMap.ker (smoothLogD D ⊤ 0) := by
  have h : (smoothWeightSubmodule D ⊤ 0 (0-1)).comap (smoothZeroRelativeCycles D 0).subtype = ⊥ := by
    rw [step_zero D ⊤ 0 (0-1) (by omega)]
    exact LinearMap.ker_eq_bot.2 Subtype.val_injective
  have hc : smoothZeroRelativeCycles D 0 = LinearMap.ker (smoothLogD D ⊤ 0) := by
    unfold smoothZeroRelativeCycles
    simp only [step_full D ⊤ 0 le_rfl, top_inf_eq, step_zero D ⊤ 1 (0-1) (by omega), LinearMap.ker]
  change ((smoothZeroRelativeCycles D 0) ⧸ _) ≃ₗ[ℂ] _
  rw [h]
  let E := smoothZeroRelativeCycles D 0
  let i : E →ₗ[ℂ] E := LinearMap.id
  have hi : i.ker = ⊥ := LinearMap.ker_id
  let e : (E ⧸ (⊥ : Submodule ℂ E)) ≃ₗ[ℂ] E := by
    rw [← hi]
    exact LinearMap.quotKerEquivOfSurjective i Function.surjective_id
  exact e.trans (LinearEquiv.ofEq _ _ hc)


end CodexAIGC.SmoothLogZeroCycles

namespace CodexAIGC.SmoothLogClosedZero

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

local instance : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ, Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem restrict_value {V W : Opens X.space} (h : W ≤ V) (a : SmoothForms X V 0)
    (y : W) : manifoldComplexZeroFormValue (𝓘(ℝ, Coordinates X)) (smoothRestrict X h 0 a) y =
      manifoldComplexZeroFormValue (𝓘(ℝ, Coordinates X)) a ⟨y.val, h y.property⟩ := by
  let I := 𝓘(ℝ, Coordinates X)
  change complexPullback I I (fun x : W => (⟨x.val, h x.property⟩ : V))
    (contMDiff_inclusion h) a y (fun i : Fin 0 => Fin.elim0 i) = _
  rw [complexPullback_apply]
  apply congrArg (a ⟨y.val, h y.property⟩)
  exact Subsingleton.elim _ _

private theorem ordinary_mem (V : Opens X.space) (a : SmoothForms X V 0) :
    SmoothLogWeightMembership D V 0 0 (smoothRestrict X inf_le_left 0 a) := by
  rw [SmoothLogWeightMembership, if_neg (by decide : ¬ (0 : ℤ) < 0)]
  intro x hx
  obtain ⟨c⟩ := D.adapted x
  let O : Opens X.space := V ⊓ ⟨c.chart.val.source, c.chart.val.open_source⟩
  have hOV : O ≤ V := inf_le_left
  have hC : (O : Set X.space) ⊆ c.chart.val.source := fun _ h => h.2
  refine ⟨c, O, hOV, ⟨hx, c.contains⟩, hC, .ordinary 0 (smoothRestrict X hOV 0 a), ?_⟩
  apply manifoldComplexZeroFormValue_injective (𝓘(ℝ, Coordinates X))
  funext y
  change manifoldComplexZeroFormValue _ (smoothRestrict X (inf_le_inf hOV le_rfl) 0
    (smoothRestrict X inf_le_left 0 a)) y =
      manifoldComplexZeroFormValue _ (smoothRestrict X inf_le_left 0 (smoothRestrict X hOV 0 a)) y
  rw [restrict_value, restrict_value, restrict_value, restrict_value]

private def underlying (V : Opens X.space) :
    LinearMap.ker (smoothLogD D V 0) →ₗ[ℂ] LinearMap.ker (smoothD X (V ⊓ D.openComplement) 0) where
  toFun a := ⟨a.val.val, congrArg Subtype.val a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Weight-zero closed smooth logarithmic sections are exactly the locally
constant functions on the original open set, including across the divisor. -/
def iso (V : Opens X.space) : LinearMap.ker (smoothLogD D V 0) ≃ₗ[ℂ] LocallyConstant V ℂ := by
  let U := V ⊓ D.openComplement
  let I := 𝓘(ℝ, Coordinates X)
  let e := manifoldComplexClosedZeroLocallyConstantEquiv (M := U) I
  let r := SNCComplementLocallyConstant.restrictionIso D V ℂ
  have hu : Function.Bijective (underlying D V) := by
    constructor
    · intro a b h
      have he : a.val.val = b.val.val := congrArg
        (fun t : LinearMap.ker (smoothD X U 0) => t.val) h
      exact Subtype.ext (Subtype.ext he)
    · intro b
      let f : LocallyConstant U ℂ := e b
      let g : LocallyConstant V ℂ := r.symm f
      let a : SmoothForms X V 0 := manifoldLocallyConstantComplexZeroForm I g
      have hv : smoothRestrict X inf_le_left 0 a = b.val := by
        apply manifoldComplexZeroFormValue_injective I
        funext y
        rw [restrict_value, manifoldLocallyConstantComplexZeroForm_value]
        exact LocallyConstant.congr_fun (r.apply_symm_apply f) y
      let a' : SmoothLogForm D V 0 := ⟨b.val, hv ▸ ordinary_mem D V a⟩
      refine ⟨⟨a', Subtype.ext b.property⟩, ?_⟩
      rfl
  exact (LinearEquiv.ofBijective (underlying D V) hu).trans (e.trans r.symm)


end CodexAIGC.SmoothLogClosedZero

namespace CodexAIGC.Remark44GradedZero

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- Both original degree-zero groups are identified with locally constant
sections at weight zero, and both are zero in every other weight. -/
def iso (m : ℤ) : hypercohomology ℂ X.space (gradedLogPlus D m) 0 ≃ₗ[ℂ]
    smoothZeroGradedCohomology D m := by
  by_cases h : m = 0
  · subst m
    let e := (SmoothLogZeroCycles.zeroIso D).trans (SmoothLogClosedZero.iso D (⊤ : Opens X.space))
    exact (HolomorphicGradedGlobalZero.zeroIso D (gradedLogPlus D 0) rfl).trans e.symm
  letI : Subsingleton (hypercohomology ℂ X.space (gradedLogPlus D m) 0) :=
    ModuleCat.isZero_iff_subsingleton.1 (HolomorphicGradedGlobalZero.isZero_of_ne D m h (gradedLogPlus D m) rfl)
  letI : Subsingleton (smoothZeroGradedCohomology D m) := SmoothLogZeroCycles.subsingleton_of_ne D m h
  exact LinearEquiv.ofSubsingleton
    (hypercohomology ℂ X.space (gradedLogPlus D m) 0) (smoothZeroGradedCohomology D m)


end CodexAIGC.Remark44GradedZero

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

theorem remark_4_4_graded_formula_zero {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℤ) :
    Nonempty (hypercohomology ℂ X.space (gradedLogPlus D m) 0 ≃ₗ[ℂ]
      smoothZeroGradedCohomology D m) :=
  ⟨CodexAIGC.Remark44GradedZero.iso D m⟩

theorem remark_4_4_global {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    Nonempty ((smoothLogGlobal D).homology p ≃ₗ[ℂ]
      ordinaryCohomology ℂ (TopCat.of D.openComplement) p) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.remark_4_4_graded_formula_zero
