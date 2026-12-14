import CodexAIGCPetersSteenbrinkCh04Sec02Residue
import CodexAIGCManifoldComplexDeRhamPullback
import CodexAIGCCochainCohomologySubspaces
import CodexAIGCNativeGodementSectionsBoundedFunctor
import CodexAIGCNativeGodementHypercohomologyComputation
import CodexAIGCNativeGlobalSectionsScalarComparison
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Geometry.Manifold.PartitionOfUnity
import CodexAIGCManifoldComplexDeRhamZeroCohomology
import CodexAIGCClosedSingleDegreeChainMap
import CodexAIGCHolomorphicMapSmooth
import CodexAIGCExtendToFunctorMap
import CodexAIGCComplexSmoothAugmentation
import CodexAIGCComplexSmoothGodementComparison
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Topology.Compactness.LocallyFinite
import CodexAIGCHolomorphicChartRealDictionary
import CodexAIGCManifoldCoefficientChartDictionary
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Group.Integral
import CodexAIGCManifoldComplexExteriorDerivativeDictionary
import Mathlib.Topology.UrysohnsLemma

/-! Genuine complex orientation, integration, de Rham classes and Poincare-adjoint
Gysin maps. These are additional prerequisites, with unproved construction lemmas.
The Gysin identity is NOT assumed as a field of a compactification. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MeasureTheory
open scoped Manifold ContDiff
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves ManifoldDifferentialForms

def smoothGlobalNat (X : AnalyticManifold) : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of ℂ (SmoothForms X ⊤ p))
    (fun p => ModuleCat.ofHom (smoothD X ⊤ p)) (by
      intro p
      apply ModuleCat.hom_ext
      exact smoothD_squared X ⊤ p)

def smoothGlobal (X : AnalyticManifold) : CochainComplex (ModuleCat ℂ) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℂ)).obj (smoothGlobalNat X)

def smoothFormSupport (X : AnalyticManifold) (p : ℕ) (a : SmoothForms X ⊤ p) :
    Set X.space :=
  {x | a (⟨x, by simp⟩ : (⊤ : Opens X.space)) ≠ 0}

def compactSmoothSubmodule (X : AnalyticManifold) (p : ℕ) :
    Submodule ℂ (SmoothForms X ⊤ p) where
  carrier := {a | IsCompact (closure (smoothFormSupport X p a))}
  zero_mem' := by
    have h : smoothFormSupport X p 0 = ∅ := by
      ext x
      simp [smoothFormSupport]
    change IsCompact (closure (smoothFormSupport X p 0))
    rw [h, closure_empty]
    exact isCompact_empty
  add_mem' := by
    intro a b ha hb
    have h : smoothFormSupport X p (a+b) ⊆
        smoothFormSupport X p a ∪ smoothFormSupport X p b := by
      intro x hx
      by_contra hn
      have hzero := not_or.mp hn
      have ha0 : a (⟨x, by simp⟩ : (⊤ : Opens X.space)) = 0 := by
        simpa only [smoothFormSupport, Set.mem_setOf_eq, not_not] using hzero.1
      have hb0 : b (⟨x, by simp⟩ : (⊤ : Opens X.space)) = 0 := by
        simpa only [smoothFormSupport, Set.mem_setOf_eq, not_not] using hzero.2
      apply hx
      change a _ + b _ = 0
      rw [ha0, hb0, add_zero]
    exact (ha.union hb).of_isClosed_subset isClosed_closure
      (by rw [← closure_union]; exact closure_mono h)
  smul_mem' := by
    intro r a ha
    have h : smoothFormSupport X p (r • a) ⊆ smoothFormSupport X p a := by
      intro x hx
      by_contra hn
      have ha0 : a (⟨x, by simp⟩ : (⊤ : Opens X.space)) = 0 := by
        simpa only [smoothFormSupport, Set.mem_setOf_eq, not_not] using hn
      apply hx
      change r • a _ = 0
      rw [ha0, smul_zero]
    exact ha.of_isClosed_subset isClosed_closure (closure_mono h)

abbrev CompactSmoothForm (X : AnalyticManifold) (p : ℕ) :=
  ↥(compactSmoothSubmodule X p)

def positiveComplexRealBasis (X : AnalyticManifold) (i : Fin (2*X.dimension)) :
    Coordinates X :=
  Pi.single ⟨i.val/2, by have h := i.isLt; omega⟩
    (if i.val % 2 = 0 then 1 else Complex.I)

def tangentCoordinateInverse (X : AnalyticManifold) (V : Opens X.space) (y : V) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    Coordinates X →ₗ[ℝ] TangentSpace (𝓘(ℝ, Coordinates X)) y := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact (LinearEquiv.ofBijective (tangentCoordinateMap X V y).toLinearMap
    (by
      let e := trivializationAt (Coordinates X) (TangentSpace (𝓘(ℝ, Coordinates X))) y
      have he : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
      change Function.Bijective (e.continuousLinearMapAt ℝ y)
      rw [← e.coe_continuousLinearEquivAt_eq (R := ℝ) he]
      exact (e.continuousLinearEquivAt ℝ y he).bijective)).symm.toLinearMap

/-- Coordinate density of a top form in the positive frame
(dx_1,dy_1,...,dx_n,dy_n), with Lebesgue measure on C^n. -/
def coordinateTopIntegrand (X : AnalyticManifold) (c : Chart X)
    (a : SmoothForms X ⊤ (2*X.dimension)) (z : Coordinates X) : ℂ := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  let x : (⊤ : Opens X.space) := ⟨c.val.symm z, by simp⟩
  exact if z ∈ c.val.target then
    a x (fun j => tangentCoordinateInverse X ⊤ x
      (fderiv ℝ (fun w => (selectedAtlasChart X x.val).val (c.val.symm w)) z
        (positiveComplexRealBasis X j)))
    else 0

/-- A genuine smooth, locally finite, compactly supported partition subordinate
to complex coordinate charts. The countable index can be empty for an empty space. -/
structure IntegrationPartition (X : AnalyticManifold) where
  index : Type
  countable : Countable index
  chart : index → Chart X
  weight : index → X.space → ℝ
  smooth : ∀ i,
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, ℝ)) ∞ (weight i)
  nonnegative : ∀ i x, 0 ≤ weight i x
  compact : ∀ i, IsCompact (closure (Function.support (weight i)))
  subordinate : ∀ i, closure (Function.support (weight i)) ⊆ (chart i).val.source
  locallyFinite : LocallyFinite (fun i => closure (Function.support (weight i)))
  sum_one : ∀ x, HasSum (fun i => weight i x) 1

theorem exists_integrationPartition (X : AnalyticManifold) :
    Nonempty (IntegrationPartition X) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI : LocallyCompactSpace X.space := ChartedSpace.locallyCompactSpace (Coordinates X) X.space
  letI : SigmaCompactSpace X.space := by infer_instance
  have hU (x : X.space) : (selectedAtlasChart X x).val.source ∈ nhds x :=
    (selectedAtlasChart X x).val.open_source.mem_nhds (Classical.choose_spec (X.covers x)).2
  obtain ⟨ι,f,hf⟩ := SmoothBumpCovering.exists_isSubordinate (𝓘(ℝ, Coordinates X))
    isClosed_univ (fun x _ => hU x)
  letI : Encodable ι := f.locallyFinite.encodable (fun i => (f i).nonempty_support)
  let rho := f.toSmoothPartitionOfUnity
  refine ⟨{
    index := ι
    countable := inferInstance
    chart := fun i => selectedAtlasChart X (f.c i)
    weight := fun i => rho i
    smooth := fun i => (rho i).contMDiff
    nonnegative := fun i x => rho.nonneg i x
    compact := ?_
    subordinate := hf.toSmoothPartitionOfUnity
    locallyFinite := rho.toPartitionOfUnity.locallyFinite_tsupport
    sum_one := ?_ }⟩
  · intro i
    have hk : IsCompact (tsupport (f i)) := (f i).hasCompactSupport
    exact hk.of_isClosed_subset isClosed_closure
      (closure_mono (f.support_toSmoothPartitionOfUnity_subset i))
  · intro x
    have hs : HasSum (fun i => rho i x) (∑ i ∈ rho.finsupport x, rho i x) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by
        by_contra hn
        exact hi ((rho.mem_finsupport x).2 hn))
    simpa only [rho.sum_finsupport x (Set.mem_univ x)] using hs

def integrationPartition (X : AnalyticManifold) : IntegrationPartition X :=
  Classical.choice (exists_integrationPartition X)

/-- Actual integration: coordinate Lebesgue integrals, summed using a smooth
partition of unity. Independence, linearity and Stokes are separate theorems. -/
def integrateTopWith (X : AnalyticManifold) (P : IntegrationPartition X)
    (a : SmoothForms X ⊤ (2*X.dimension)) : ℂ :=
  ∑' i : P.index, ∫ z : Coordinates X,
    (P.weight i ((P.chart i).val.symm z) : ℂ) *
      coordinateTopIntegrand X (P.chart i) a z

def integrateTop (X : AnalyticManifold)
    (a : SmoothForms X ⊤ (2*X.dimension)) : ℂ :=
  integrateTopWith X (integrationPartition X) a



/-- These use the existing cycle quotient of the native cochain complex. -/
abbrev SmoothCycles (X : AnalyticManifold) (p : ℕ) :=
  ↥((CochainDirectSum.zeroWeighted (smoothGlobal X)).cochainCycles (p : ℤ))

def smoothCycle {X : AnalyticManifold} (p : ℕ) (a : SmoothForms X ⊤ p)
    (ha : smoothD X ⊤ p a=0) : SmoothCycles X p := by
  let e₀ := (smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)
  let e₁ := (smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f (p+1) = (p : ℤ)+1 by simp)
  refine ⟨e₀.inv.hom a, ?_⟩
  change ((smoothGlobal X).d (p : ℤ) ((p : ℤ)+1)).hom (e₀.inv.hom a) = 0
  have hd := (smoothGlobalNat X).extend_d_eq ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)
    (show ComplexShape.embeddingUpNat.f (p+1) = (p : ℤ)+1 by simp)
  change (smoothGlobal X).d (p : ℤ) ((p : ℤ)+1) =
    e₀.hom ≫ (smoothGlobalNat X).d p (p+1) ≫ e₁.inv at hd
  rw [hd]
  have he : e₀.hom.hom (e₀.inv.hom a) = a := by
    exact ConcreteCategory.congr_hom e₀.inv_hom_id a
  have hz : ((smoothGlobalNat X).d p (p+1)).hom a = 0 := by
    simpa only [smoothGlobalNat, CochainComplex.of_d, ModuleCat.hom_ofHom] using ha
  exact (congrArg (fun b => e₁.inv.hom (((smoothGlobalNat X).d p (p+1)).hom b)) he).trans
    ((congrArg (fun b => e₁.inv.hom b) hz).trans (map_zero _))

def smoothCohomologyClass (X : AnalyticManifold) (p : ℕ) :
    SmoothCycles X p →ₗ[ℂ] (smoothGlobal X).homology (p : ℤ) :=
  (CochainDirectSum.zeroWeighted (smoothGlobal X)).cohomologyProjection (p : ℤ)

/-- A reference to the actual constant augmentation is needed to fix the
de Rham comparison, rather than choosing an arbitrary vector-space isomorphism. -/
def smoothFormPresheaf (X : AnalyticManifold) (p : ℕ) :
    TopCat.Presheaf (ModuleCat ℂ) X.space where
  obj V := ModuleCat.of ℂ (SmoothForms X V.unop p)
  map f := ModuleCat.ofHom (smoothRestrict X (leOfHom f.unop) p)
  map_id := by
    intro V
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact complexPullback_id (𝓘(ℝ, Coordinates X)) a
  map_comp := by
    intro U V W f g
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact complexPullback_comp (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X))
      (𝓘(ℝ, Coordinates X))
      (fun x : W.unop => (⟨x.val, (leOfHom g.unop) x.property⟩ : V.unop))
      (contMDiff_inclusion (leOfHom g.unop))
      (fun x : V.unop => (⟨x.val, (leOfHom f.unop) x.property⟩ : U.unop))
      (contMDiff_inclusion (leOfHom f.unop)) a

def smoothFormSheaf (X : AnalyticManifold) (p : ℕ) : ModuleSheaf ℂ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).obj
    (smoothFormPresheaf X p)

def smoothSheafDRNat (X : AnalyticManifold) : CochainComplex (ModuleSheaf ℂ X.space) ℕ :=
  CochainComplex.of (smoothFormSheaf X) (fun p =>
    (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
      {app := fun V => ModuleCat.ofHom (smoothD X V.unop p), naturality := by
        intro V W f
        letI := atlasChartedSpace X
        letI := atlasRealManifold X
        apply ModuleCat.hom_ext
        exact complexExteriorDerivativeLinear_comp_pullbackLinear
          (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X)) p
          (fun x : W.unop => (⟨x.val, (leOfHom f.unop) x.property⟩ : V.unop))
          (contMDiff_inclusion (leOfHom f.unop))}) (by
        intro p
        let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
          presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
        let δ (q : ℕ) : smoothFormPresheaf X q ⟶ smoothFormPresheaf X (q+1) :=
          { app := fun V => ModuleCat.ofHom (smoothD X V.unop q)
            naturality := by
              intro V W f
              letI := atlasChartedSpace X
              letI := atlasRealManifold X
              apply ModuleCat.hom_ext
              exact complexExteriorDerivativeLinear_comp_pullbackLinear
                (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X)) q
                (fun x : W.unop => (⟨x.val, (leOfHom f.unop) x.property⟩ : V.unop))
                (contMDiff_inclusion (leOfHom f.unop)) }
        change F.map (δ p) ≫ F.map (δ (p+1)) = 0
        rw [← F.map_comp]
        have h : δ p ≫ δ (p+1) = 0 := by
          apply NatTrans.ext
          funext V
          apply ModuleCat.hom_ext
          exact smoothD_squared X V.unop p
        rw [h]
        exact F.map_zero _ _)

def smoothSheafDR (X : AnalyticManifold) := extendNat (smoothSheafDRNat X)

theorem smoothSheafDR_bounded (X : AnalyticManifold) :
    ∃ n : ℤ, (smoothSheafDR X).IsStrictlyGE n := by
  exact ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
    ((smoothSheafDRNat X).extend ComplexShape.embeddingUpNat) 0)⟩

def smoothSheafPlus (X : AnalyticManifold) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨smoothSheafDR X, smoothSheafDR_bounded X⟩

/-- Constants really map to constant degree-zero forms. The ordinary adjunction
from the constant presheaf determines the map on the sheaf of locally constant sections. -/
def constantSmoothZero (X : AnalyticManifold) :
    (Functor.const (Opens X.space)ᵒᵖ).obj (ModuleCat.of ℂ ℂ) ⟶ smoothFormPresheaf X 0 := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  let A (V : Opens X.space) (c : ℂ) : SmoothForms X V 0 :=
    smoothZeroForm X V (fun _ => c) contMDiff_const
  have hA (V : Opens X.space) (c : ℂ) (y : V)
      (v : Fin 0 → TangentSpace (𝓘(ℝ, Coordinates X)) y) : A V c y v = c := by
    have hv : v = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
    rw [hv]
    exact Classical.choose_spec (exists_smoothZeroForm X V (fun _ => c) contMDiff_const) y
  refine { app := fun V => ModuleCat.ofHom { toFun := A V.unop, map_add' := ?_, map_smul' := ?_ }, naturality := ?_ }
  · intro c d
    apply ContMDiffSection.ext
    intro y
    ext v
    change A V.unop (c+d) y v = A V.unop c y v + A V.unop d y v
    rw [hA,hA,hA]
  · intro r c
    apply ContMDiffSection.ext
    intro y
    ext v
    change A V.unop (r*c) y v = r * A V.unop c y v
    rw [hA,hA]
  · intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply ContMDiffSection.ext
    intro y
    ext v
    change A W.unop c y v =
      complexPullback (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X))
        (fun x : W.unop => (⟨x.val, (leOfHom f.unop) x.property⟩ : V.unop))
        (contMDiff_inclusion (leOfHom f.unop)) (A V.unop c) y v
    rw [complexPullback_apply,hA,hA]

def constantSmoothSheafZero (X : AnalyticManifold) :
    constantSheaf ℂ X.space ⟶ smoothFormSheaf X 0 :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
    (constantSmoothZero X)

theorem exists_constantSmoothAugmentation (X : AnalyticManifold) :
    ∃! a : constantComplex ℂ X.space ⟶ smoothSheafDR X,
      a.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf ℂ X.space)).hom ≫
          constantSmoothSheafZero X ≫
            ((smoothSheafDRNat X).extendXIso ComplexShape.embeddingUpNat rfl).inv := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  have hd (V : Opens X.space) (c : ℂ) :
      smoothD X V 0 (smoothZeroForm X V (fun _ => c) contMDiff_const) = 0 := by
    have he : smoothZeroForm X V (fun _ => c) contMDiff_const =
        manifoldLocallyConstantComplexZeroForm (𝓘(ℝ, Coordinates X))
          (LocallyConstant.const V c) := by
      apply manifoldComplexZeroFormValue_injective
      funext y
      exact (Classical.choose_spec (exists_smoothZeroForm X V (fun _ => c) contMDiff_const) y).trans
        (manifoldLocallyConstantComplexZeroForm_value (𝓘(ℝ, Coordinates X))
          (LocallyConstant.const V c) y).symm
    rw [he]
    exact manifoldLocallyConstantComplexZeroForm_closed (𝓘(ℝ, Coordinates X)) _
  let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
    presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let δ : smoothFormPresheaf X 0 ⟶ smoothFormPresheaf X 1 :=
    { app := fun V => ModuleCat.ofHom (smoothD X V.unop 0)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        exact complexExteriorDerivativeLinear_comp_pullbackLinear
          (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X)) 0
          (fun x : W.unop => (⟨x.val, (leOfHom f.unop) x.property⟩ : V.unop))
          (contMDiff_inclusion (leOfHom f.unop)) }
  have hP : constantSmoothZero X ≫ δ = 0 := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact hd V.unop c
  have hz : constantSmoothSheafZero X ≫ (smoothSheafDRNat X).d 0 1 = 0 := by
    change F.map (constantSmoothZero X) ≫ F.map δ = 0
    rw [← F.map_comp,hP]
    exact F.map_zero _ _
  let M := constantSheaf ℂ X.space
  let K := smoothSheafDRNat X
  let u := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
    constantSmoothSheafZero X ≫ (K.extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv
  apply CodexAIGC.ClosedSingleDegreeChainMap.exists_map M (smoothSheafDR X) u
  change u ≫ (K.extend ComplexShape.embeddingUpNat).d 0 1 = 0
  rw [K.extend_d_eq ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
    (show ComplexShape.embeddingUpNat.f 1 = (1 : ℤ) from rfl)]
  dsimp [u]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (constantSmoothSheafZero X), hz, zero_comp, comp_zero]

def constantSmoothAugmentation (X : AnalyticManifold) :=
  Classical.choose (exists_constantSmoothAugmentation X)

theorem constantSmoothAugmentation_quasiIso (X : AnalyticManifold) :
    QuasiIso (constantSmoothAugmentation X) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  let J := 𝓘(ℝ, Coordinates X)
  let F := SheafifiedLocalExactness.sheafify ℂ (TopCat.of X.space)
  let a : constantComplex ℂ X.space ⟶ smoothSheafDR X :=
    ComplexSmoothAugmentation.integerAugmentation (M := X.space) J
  have hc : ComplexSmoothConstantKernel.constantMap (M := X.space) J = constantSmoothZero X := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change ComplexSmoothConstantKernel.constantForm J V.unop c =
      smoothZeroForm X V.unop (fun _ => c) contMDiff_const
    apply manifoldComplexZeroFormValue_injective J
    funext y
    exact (ComplexSmoothConstantKernel.constantForm_value J V.unop c y).trans
      (Classical.choose_spec (exists_smoothZeroForm X V.unop (fun _ => c) contMDiff_const) y).symm
  let e0 := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf ℂ X.space)
  let eK := (smoothSheafDRNat X).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
  have h : a.f 0 = e0.hom ≫ F.map (ComplexSmoothConstantKernel.constantMap (M := X.space) J) ≫
      eK.inv :=
    ComplexSmoothAugmentation.integerAugmentation_f_zero (M := X.space) J
  have ha : a.f 0 = e0.hom ≫ constantSmoothSheafZero X ≫ eK.inv :=
    h.trans (congrArg (fun u => e0.hom ≫ F.map u ≫ eK.inv) hc)
  have he : constantSmoothAugmentation X = a :=
    ((Classical.choose_spec (exists_constantSmoothAugmentation X)).2 a ha).symm
  rw [he]
  exact (show QuasiIso a from ComplexSmoothAugmentation.integerAugmentation_quasiIso J)

/-- The actual presheaf sheafification unit on global sections, followed by
the already existing canonical Godement augmentation. -/
theorem exists_smoothToGodement (X : AnalyticManifold) :
    ∃! g : smoothGlobal X ⟶
      ((nativeGodementSectionsBoundedFunctor ℂ X.space).obj (smoothSheafPlus X)).complex,
      ∀ p : ℕ, g.f p =
        ((smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
        (((sheafificationAdjunction
          (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.app
            (smoothFormPresheaf X p)).app (op ⊤)) ≫
        (NativeSheafCoefficients.globalSectionsWholeIso X.space ℂ).inv.app
          (smoothFormSheaf X p) ≫
        ((nativeGlobalSections ℂ X.space).map
          (((smoothSheafDRNat X).extendXIso ComplexShape.embeddingUpNat rfl).inv ≫
            ((nativeBoundedGodementTotalAugmentation ℂ X.space).app (smoothSheafPlus X)).hom.f p)) :=
  by
    let K := smoothSheafDRNat X
    let G := nativeGlobalSections ℂ X.space
    letI : G.IsRightAdjoint := by
      dsimp only [G,nativeGlobalSections]
      infer_instance
    letI : G.Additive := Functor.additive_of_preserves_binary_products _
    let W := NativeSheafCoefficients.wholeSections X.space ℂ
    let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
      presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
    let s (p : ℕ) := ((sheafificationAdjunction
      (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.app
        (smoothFormPresheaf X p)).app (op ⊤)
    let delta (p : ℕ) : smoothFormPresheaf X p ⟶ smoothFormPresheaf X (p+1) :=
      { app := fun V => ModuleCat.ofHom (smoothD X V.unop p)
        naturality := by
          intro V U u
          letI := atlasChartedSpace X
          letI := atlasRealManifold X
          apply ModuleCat.hom_ext
          exact complexExteriorDerivativeLinear_comp_pullbackLinear
            (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X)) p
            (fun x : U.unop => (⟨x.val, (leOfHom u.unop) x.property⟩ : V.unop))
            (contMDiff_inclusion (leOfHom u.unop)) }
    have hs (p : ℕ) : (smoothGlobalNat X).d p (p+1) ≫ s (p+1) =
        s p ≫ W.map (K.d p (p+1)) := by
      have h := (sheafificationAdjunction
        (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.naturality (delta p)
      have ht := NatTrans.congr_app h (op ⊤)
      simp only [Functor.id_map, Functor.comp_map, NatTrans.comp_app] at ht
      simp only [smoothGlobalNat, K, smoothSheafDRNat, CochainComplex.of_d]
      exact ht
    let a : smoothGlobalNat X ⟶ (G.mapHomologicalComplex (.up ℕ)).obj K :=
      { f := fun p => s p ≫ (NativeSheafCoefficients.globalSectionsWholeIso X.space ℂ).inv.app
          (smoothFormSheaf X p)
        comm' := by
          intro i j hij
          have hj : i+1=j := hij
          subst j
          let e := NativeSheafCoefficients.globalSectionsWholeIso X.space ℂ
          have he := e.inv.naturality (K.d i (i+1))
          change (s i ≫ e.inv.app (K.X i)) ≫ G.map (K.d i (i+1)) =
            (smoothGlobalNat X).d i (i+1) ≫ (s (i+1) ≫ e.inv.app (K.X (i+1)))
          calc
            _ = s i ≫ (e.inv.app (K.X i) ≫ G.map (K.d i (i+1))) := Category.assoc _ _ _
            _ = s i ≫ (W.map (K.d i (i+1)) ≫ e.inv.app (K.X (i+1))) :=
              congrArg (fun t => s i ≫ t) he.symm
            _ = (s i ≫ W.map (K.d i (i+1))) ≫ e.inv.app (K.X (i+1)) :=
              (Category.assoc _ _ _).symm
            _ = ((smoothGlobalNat X).d i (i+1) ≫ s (i+1)) ≫ e.inv.app (K.X (i+1)) :=
              congrArg (fun t => t ≫ e.inv.app (K.X (i+1))) (hs i).symm
            _ = _ := Category.assoc _ _ _ }
    let w := CodexAIGC.ExtendToFunctorMap.map G K ComplexShape.embeddingUpNat a
    let aug := ((nativeBoundedGodementTotalAugmentation ℂ X.space).app (smoothSheafPlus X)).hom
    let g : smoothGlobal X ⟶
        ((nativeGodementSectionsBoundedFunctor ℂ X.space).obj (smoothSheafPlus X)).complex :=
      w ≫ (G.mapHomologicalComplex (.up ℤ)).map aug
    have hg (p : ℕ) : g.f p =
        ((smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
        s p ≫ (NativeSheafCoefficients.globalSectionsWholeIso X.space ℂ).inv.app
          (smoothFormSheaf X p) ≫
        G.map ((K.extendXIso ComplexShape.embeddingUpNat
          (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)).inv ≫ aug.f p) := by
      have hw := CodexAIGC.ExtendToFunctorMap.map_f G K ComplexShape.embeddingUpNat a p
      change w.f p = _ at hw
      have h := congrArg (fun t => t ≫ G.map (aug.f p)) hw
      change w.f p ≫ G.map (aug.f p) = _
      exact h.trans (by simp only [a, Category.assoc, CategoryTheory.Functor.map_comp])
    refine ⟨g,hg,?_⟩
    intro u hu
    apply HomologicalComplex.Hom.ext
    funext n
    by_cases hn : 0 ≤ n
    · have h := (hu n.toNat).trans (hg n.toNat).symm
      have he : (n.toNat : ℤ) = n := by omega
      exact Eq.mp (congrArg (fun k : ℤ => u.f k = g.f k) he) h
    · exact ((smoothGlobalNat X).isZero_extend_X ComplexShape.embeddingUpNat n (by
        intro p hp
        change (p : ℤ) = n at hp
        omega)).eq_of_src _ _

def smoothToGodement (X : AnalyticManifold) :=
  Classical.choose (exists_smoothToGodement X)

def godementHyperIso (X : AnalyticManifold)
    (C : CochainComplex.Plus (ModuleSheaf ℂ X.space)) (k : ℤ) :
    (((nativeGodementSectionsBoundedFunctor ℂ X.space).obj C).complex.homology k) ≅
      hypercohomology ℂ X.space C k :=
  (nativeGodementHypercohomologyComputedIso ℂ X.space C k).symm

/-- Defined from canonical augmentation maps; comparison isomorphism proofs
may be sorry, but its underlying map is not a new arbitrary datum. -/
theorem exists_deRhamComparison (X : AnalyticManifold) (k : ℤ) :
    ∃! e : (smoothGlobal X).homology k ≃ₗ[ℂ] ordinaryCohomology ℂ X.space k,
      let a : constantPlus ℂ X.space ⟶ smoothSheafPlus X := ⟨constantSmoothAugmentation X⟩
      let H := nativeHypercohomologyFunctor ℂ X.space k
      let Q := (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q
      e.toLinearMap =
        (LinearEquiv.ofBijective ((H.map (Q.map a)).hom) (by
          letI : IsIso (Q.map a) := Localization.inverts Q
            (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)) a
              (constantSmoothAugmentation_quasiIso X)
          letI : IsIso (H.map (Q.map a)) := H.map_isIso (Q.map a)
          exact (asIso (H.map (Q.map a))).toLinearEquiv.bijective)).symm.toLinearMap.comp
          ((godementHyperIso X (smoothSheafPlus X) k).hom.hom.comp
            (HomologicalComplex.homologyMap (smoothToGodement X) k).hom) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI : LocallyCompactSpace X.space := ChartedSpace.locallyCompactSpace (Coordinates X) X.space
  letI : SigmaCompactSpace X.space := by infer_instance
  let J := 𝓘(ℝ, Coordinates X)
  have hq : QuasiIso (smoothToGodement X) := by
    let K := smoothSheafDRNat X
    let G := nativeGlobalSections ℂ X.space
    letI : G.IsRightAdjoint := by
      dsimp only [G,nativeGlobalSections]
      infer_instance
    letI : G.Additive := Functor.additive_of_preserves_binary_products _
    let W := NativeSheafCoefficients.wholeSections X.space ℂ
    let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
      presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
    let s (p : ℕ) := ((sheafificationAdjunction
      (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.app
        (smoothFormPresheaf X p)).app (op ⊤)
    let delta (p : ℕ) : smoothFormPresheaf X p ⟶ smoothFormPresheaf X (p+1) :=
      { app := fun V => ModuleCat.ofHom (smoothD X V.unop p)
        naturality := by
          intro V U u
          letI := atlasChartedSpace X
          letI := atlasRealManifold X
          apply ModuleCat.hom_ext
          exact complexExteriorDerivativeLinear_comp_pullbackLinear
            (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X)) p
            (fun x : U.unop => (⟨x.val, (leOfHom u.unop) x.property⟩ : V.unop))
            (contMDiff_inclusion (leOfHom u.unop)) }
    have hs (p : ℕ) : (smoothGlobalNat X).d p (p+1) ≫ s (p+1) =
        s p ≫ W.map (K.d p (p+1)) := by
      have h := (sheafificationAdjunction
        (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.naturality (delta p)
      have ht := NatTrans.congr_app h (op ⊤)
      simp only [Functor.id_map, Functor.comp_map, NatTrans.comp_app] at ht
      simp only [smoothGlobalNat, K, smoothSheafDRNat, CochainComplex.of_d]
      exact ht
    let a : smoothGlobalNat X ⟶ (G.mapHomologicalComplex (.up ℕ)).obj K :=
      { f := fun p => s p ≫ (NativeSheafCoefficients.globalSectionsWholeIso X.space ℂ).inv.app
          (smoothFormSheaf X p)
        comm' := by
          intro i j hij
          have hj : i+1=j := hij
          subst j
          let e := NativeSheafCoefficients.globalSectionsWholeIso X.space ℂ
          have he := e.inv.naturality (K.d i (i+1))
          change (s i ≫ e.inv.app (K.X i)) ≫ G.map (K.d i (i+1)) =
            (smoothGlobalNat X).d i (i+1) ≫ (s (i+1) ≫ e.inv.app (K.X (i+1)))
          calc
            _ = s i ≫ (e.inv.app (K.X i) ≫ G.map (K.d i (i+1))) := Category.assoc _ _ _
            _ = s i ≫ (W.map (K.d i (i+1)) ≫ e.inv.app (K.X (i+1))) :=
              congrArg (fun t => s i ≫ t) he.symm
            _ = (s i ≫ W.map (K.d i (i+1))) ≫ e.inv.app (K.X (i+1)) :=
              (Category.assoc _ _ _).symm
            _ = ((smoothGlobalNat X).d i (i+1) ≫ s (i+1)) ≫ e.inv.app (K.X (i+1)) :=
              congrArg (fun t => t ≫ e.inv.app (K.X (i+1))) (hs i).symm
            _ = _ := Category.assoc _ _ _ }
    let w := CodexAIGC.ExtendToFunctorMap.map G K ComplexShape.embeddingUpNat a
    let aug := ((nativeBoundedGodementTotalAugmentation ℂ X.space).app (smoothSheafPlus X)).hom
    let g : smoothGlobal X ⟶
        ((nativeGodementSectionsBoundedFunctor ℂ X.space).obj (smoothSheafPlus X)).complex :=
      w ≫ (G.mapHomologicalComplex (.up ℤ)).map aug
    have hg (p : ℕ) : g.f p =
        ((smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
        s p ≫ (NativeSheafCoefficients.globalSectionsWholeIso X.space ℂ).inv.app
          (smoothFormSheaf X p) ≫
        G.map ((K.extendXIso ComplexShape.embeddingUpNat
          (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)).inv ≫ aug.f p) := by
      have hw := CodexAIGC.ExtendToFunctorMap.map_f G K ComplexShape.embeddingUpNat a p
      change w.f p = _ at hw
      have h := congrArg (fun t => t ≫ G.map (aug.f p)) hw
      change w.f p ≫ G.map (aug.f p) = _
      exact h.trans (by simp only [a, Category.assoc, CategoryTheory.Functor.map_comp])
    have hP (p : ℕ) : TopCat.Presheaf.IsSheaf (smoothFormPresheaf X p) := by
      simpa only [smoothFormPresheaf,ComplexSmoothPresheafResolution.presheaf,smoothRestrict] using
        ComplexSmoothSheaf.isSheaf (M := X.space) J p
    haveI (p : ℕ) : IsIso (a.f p) := by
      letI : IsIso ((sheafificationAdjunction (Opens.grothendieckTopology X.space)
          (ModuleCat ℂ)).unit.app (smoothFormPresheaf X p)) :=
        isIso_toSheafify _ (hP p)
      change IsIso (s p ≫ (NativeSheafCoefficients.globalSectionsWholeIso X.space ℂ).inv.app
        (smoothFormSheaf X p))
      dsimp only [s]
      infer_instance
    letI : IsIso a := HomologicalComplex.Hom.isIso_of_components a
    letI : IsIso (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat) :=
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℂ)).map_isIso a
    letI : IsIso w := by
      dsimp only [w,ExtendToFunctorMap.map]
      infer_instance
    have hK (n : ℤ) : NativeGlobalSectionsAcyclic ℂ X.space ((smoothSheafPlus X).obj.X n) := by
      by_cases hn : 0 ≤ n
      · have he : ComplexShape.embeddingUpNat.f n.toNat = n := by
          change (n.toNat : ℤ) = n
          omega
        apply nativeGlobalSectionsAcyclic_of_iso ℂ X.space
          ((smoothSheafDRNat X).extendXIso ComplexShape.embeddingUpNat he).symm
        simpa only [smoothSheafDRNat,CochainComplex.of_X,smoothFormSheaf,smoothFormPresheaf,
          ComplexSmoothPresheafResolution.presheaf,smoothRestrict] using
            ComplexSmoothGammaAcyclic.globalSectionsAcyclic (M := X.space) J n.toNat
      · apply nativeGlobalSectionsAcyclic_of_isZero
        exact (smoothSheafDRNat X).isZero_extend_X ComplexShape.embeddingUpNat n (by
          intro p hp
          change (p : ℤ) = n at hp
          omega)
    letI : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map aug) :=
      nativeGlobalSections_map_quasiIso_of_acyclic_terms ℂ X.space
        ((nativeBoundedGodementTotalAugmentation ℂ X.space).app (smoothSheafPlus X)) hK
        (nativeBoundedGodementTotalTerm_acyclic ℂ X.space (smoothSheafPlus X))
    have he : smoothToGodement X = g :=
      ((Classical.choose_spec (exists_smoothToGodement X)).2 g hg).symm
    rw [he]
    change QuasiIso (w ≫ (G.mapHomologicalComplex (.up ℤ)).map aug)
    infer_instance
  letI : QuasiIso (smoothToGodement X) := hq
  let a : constantPlus ℂ X.space ⟶ smoothSheafPlus X := ⟨constantSmoothAugmentation X⟩
  let H := nativeHypercohomologyFunctor ℂ X.space k
  let Q := (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q
  letI : IsIso (Q.map a) := Localization.inverts Q
    (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)) a
      (constantSmoothAugmentation_quasiIso X)
  letI : IsIso (H.map (Q.map a)) := H.map_isIso (Q.map a)
  let eA := LinearEquiv.ofBijective ((H.map (Q.map a)).hom)
    (asIso (H.map (Q.map a))).toLinearEquiv.bijective
  let eG := (asIso (HomologicalComplex.homologyMap (smoothToGodement X) k)).toLinearEquiv
  let eH := (godementHyperIso X (smoothSheafPlus X) k).toLinearEquiv
  refine ⟨(eG.trans eH).trans eA.symm, rfl, ?_⟩
  intro e heq
  apply LinearEquiv.toLinearMap_injective
  exact heq

def deRhamComparison (X : AnalyticManifold) (k : ℤ) :=
  Classical.choose (exists_deRhamComparison X k)

def deRhamClass (X : AnalyticManifold) (p : ℕ) (a : SmoothForms X ⊤ p)
    (ha : smoothD X ⊤ p a=0) : ordinaryCohomology ℂ X.space (p : ℤ) :=
  deRhamComparison X p (smoothCohomologyClass X p (smoothCycle p a ha))

/-- Actual smooth pullback, reused from the manifold differential-form theory. -/
def smoothPullback (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) (p : ℕ) :
    SmoothForms Y ⊤ p →ₗ[ℂ] SmoothForms X ⊤ p := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI := atlasChartedSpace Y
  letI := atlasRealManifold Y
  exact complexPullbackLinear (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates Y)) p
    (fun x : (⊤ : Opens X.space) =>
      (⟨f x.val, by simp⟩ : (⊤ : Opens Y.space))) (by
        apply (ContMDiff.subtypeVal_comp_iff (⊤ : Opens Y.space) _).1
        exact (HolomorphicMapSmooth.smooth X Y f hf).comp contMDiff_subtype_val)

/-- Poincare adjoint characterization, including compact supports in the target.
This works for noncompact ambient manifolds as well. -/
def GysinAdjointLaw (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) (k : ℕ)
    (G : ordinaryCohomology ℂ X.space (k : ℤ) →ₗ[ℂ]
      ordinaryCohomology ℂ Y.space (k+2 : ℕ)) : Prop :=
  ∀ hdim : X.dimension+1=Y.dimension,
  ∀ (a : SmoothForms X ⊤ k) (ha : smoothD X ⊤ k a=0)
    (b : SmoothForms Y ⊤ (k+2)) (hb : smoothD Y ⊤ (k+2) b=0),
    deRhamClass Y (k+2) b hb = G (deRhamClass X k a ha) →
    ∀ (q : ℕ) (hq : k+2+q=2*Y.dimension)
      (beta : CompactSmoothForm Y q) (hbeta : smoothD Y ⊤ q beta.val=0),
      integrateTop Y (by simpa [hq] using smoothWedge Y ⊤ b beta.val) =
        integrateTop X (by
          have hd := hdim
          have he : k+q=2*X.dimension := by omega
          simpa [he] using smoothWedge X ⊤ a (smoothPullback X Y f hf q beta.val))

theorem exists_gysinComplex (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicImmersion X Y f) (hclosed : Topology.IsClosedEmbedding f)
    (hd : X.dimension+1=Y.dimension ∨ IsEmpty X.space) (k : ℕ) :
    ∃! G : ordinaryCohomology ℂ X.space (k : ℤ) →ₗ[ℂ]
      ordinaryCohomology ℂ Y.space (k+2 : ℕ),
      GysinAdjointLaw X Y f hf.1 k G := by sorry

def gysinComplex (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicImmersion X Y f) (hclosed : Topology.IsClosedEmbedding f)
    (hd : X.dimension+1=Y.dimension ∨ IsEmpty X.space) (k : ℕ) :=
  Classical.choose (exists_gysinComplex X Y f hf hclosed hd k)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

section CodexAIGCComplexOrientationBasisProof
set_option autoImplicit false

open Module

namespace CodexAIGC.ComplexOrientationBasis

private def index (n : ℕ) : (Σ _ : Fin n, Fin 2) ≃ Fin (2 * n) :=
  (Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans
    ((@finProdFinEquiv n 2).trans (finCongr (Nat.mul_comm n 2)))

/-- The interleaved real and imaginary coordinate basis. -/
def basis (n : ℕ) : Basis (Fin (2 * n)) ℝ (Fin n → ℂ) :=
  (Pi.basis (fun _ : Fin n => Complex.basisOneI)).reindex (index n)

theorem basis_eq (n : ℕ) (i : Fin (2 * n)) :
    basis n i =
      Pi.single ⟨i.val / 2, by have h := i.isLt; omega⟩
        (if i.val % 2 = 0 then 1 else Complex.I) := by
  classical
  let j : Fin n := ⟨i.val / 2, by have h := i.isLt; omega⟩
  let k : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  have hi : index n ⟨j,k⟩ = i := by
    apply Fin.ext
    change i.val % 2 + 2 * (i.val / 2) = i.val
    exact Nat.mod_add_div i.val 2
  have hs : (index n).symm i = ⟨j,k⟩ := (index n).symm_apply_eq.mpr hi.symm
  rw [basis, Basis.reindex_apply, hs, Pi.basis_apply]
  change (Pi.single j (Complex.basisOneI k) : Fin n → ℂ) =
    Pi.single j (if i.val % 2 = 0 then 1 else Complex.I)
  congr 1
  have hmod : k.val = i.val % 2 := rfl
  have hb (l : Fin 2) : Complex.basisOneI l = if l.val = 0 then 1 else Complex.I := by
    fin_cases l <;> simp [Complex.coe_basisOneI]
  rw [hb, hmod]

private theorem evaluation_real {n : ℕ} (A : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ))
    (g : (Fin n → ℂ) [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ) :
    g (A ∘ basis n) = A.det * g (basis n) := by
  let b := basis n
  change g (A ∘ b) = A.det * g b
  conv_lhs => rw [g.eq_smul_basis_det b]
  rw [AlternatingMap.smul_apply, smul_eq_mul, b.det_comp, b.det_self, mul_one, mul_comm]

theorem evaluation {n : ℕ} (A : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ))
    (g : (Fin n → ℂ) [⋀^Fin (2 * n)]→ₗ[ℝ] ℂ) :
    g (A ∘ basis n) = A.det • g (basis n) := by
  apply Complex.ext
  · rw [Complex.smul_re,smul_eq_mul]
    exact evaluation_real A (Complex.reLm.compAlternatingMap g)
  · rw [Complex.smul_im,smul_eq_mul]
    exact evaluation_real A (Complex.imLm.compAlternatingMap g)

theorem real_det_nonnegative {n : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    0 ≤ (A.restrictScalars ℝ).det := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

end CodexAIGC.ComplexOrientationBasis

#print axioms CodexAIGC.ComplexOrientationBasis.basis_eq
#print axioms CodexAIGC.ComplexOrientationBasis.evaluation
#print axioms CodexAIGC.ComplexOrientationBasis.real_det_nonnegative
end CodexAIGCComplexOrientationBasisProof

section CodexAIGCIntegralChartDensityProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.IntegralChartDensity

private def densityAt (X : AnalyticManifold)
    (a : SmoothForms X ⊤ (2 * X.dimension)) (x : (⊤ : Opens X.space))
    (L : Coordinates X →L[ℝ] Coordinates X) :
    Coordinates X [⋀^Fin (2 * X.dimension)]→ₗ[ℝ] ℂ := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact (a x).toAlternatingMap.compLinearMap ((tangentCoordinateInverse X ⊤ x).comp L.toLinearMap)

private theorem densityAt_comp (X : AnalyticManifold)
    (a : SmoothForms X ⊤ (2 * X.dimension)) (x : (⊤ : Opens X.space))
    (B A : Coordinates X →L[ℝ] Coordinates X) (v : Fin (2 * X.dimension) → Coordinates X) :
    densityAt X a x (B.comp A) v = densityAt X a x B (A ∘ v) := rfl

private theorem frame_eq (X : AnalyticManifold) :
    positiveComplexRealBasis X = ComplexOrientationBasis.basis X.dimension := by
  funext i
  exact (ComplexOrientationBasis.basis_eq X.dimension i).symm

theorem at_point (X : AnalyticManifold) (a : SmoothForms X ⊤ (2 * X.dimension))
    (c : Chart X) (z : Coordinates X) (hz : z ∈ c.val.target)
    (x : (⊤ : Opens X.space)) (hx : c.val.symm z = x.val) :
    coordinateTopIntegrand X c a z =
      densityAt X a x (fderiv ℝ (fun w => (selectedAtlasChart X x.val).val (c.val.symm w)) z)
        (ComplexOrientationBasis.basis X.dimension) := by
  have he : (⟨c.val.symm z,by simp⟩ : (⊤ : Opens X.space)) = x := Subtype.ext hx
  unfold coordinateTopIntegrand
  rw [if_pos hz, frame_eq]
  cases he
  rfl

theorem outside_chart (X : AnalyticManifold) (a : SmoothForms X ⊤ (2 * X.dimension))
    (c : Chart X) (z : Coordinates X) (hz : z ∉ c.val.target) :
    coordinateTopIntegrand X c a z = 0 := by
  unfold coordinateTopIntegrand
  exact if_neg hz

theorem zero_at_point (X : AnalyticManifold) (a : SmoothForms X ⊤ (2 * X.dimension))
    (c : Chart X) (z : Coordinates X) (hz : z ∈ c.val.target)
    (h : c.val.symm z ∉ smoothFormSupport X (2 * X.dimension) a) :
    coordinateTopIntegrand X c a z = 0 := by
  unfold coordinateTopIntegrand
  rw [if_pos hz]
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  have ha : a (⟨c.val.symm z,by simp⟩ : (⊤ : Opens X.space)) = 0 := not_not.mp h
  rw [ha]
  rfl

set_option maxHeartbeats 440000 in
theorem transform (X : AnalyticManifold) (a : SmoothForms X ⊤ (2 * X.dimension))
    (c d : Chart X) (z : Coordinates X) (hz : z ∈ c.val.target)
    (hd : c.val.symm z ∈ d.val.source) :
    coordinateTopIntegrand X c a z =
      |(fderiv ℝ (fun w => d.val (c.val.symm w)) z).det| •
      coordinateTopIntegrand X d a (d.val (c.val.symm z)) := by
  let x : (⊤ : Opens X.space) := ⟨c.val.symm z,by simp⟩
  let s := selectedAtlasChart X x.val
  let F := fun w : Coordinates X => d.val (c.val.symm w)
  let G := fun w : Coordinates X => s.val (d.val.symm w)
  let H := fun w : Coordinates X => s.val (c.val.symm w)
  let w := F z
  have hw : w ∈ d.val.target := d.val.map_source hd
  have hx : d.val.symm w = x.val := d.val.left_inv hd
  have hs : x.val ∈ s.val.source := (Classical.choose_spec (X.covers x.val)).2
  have hF : AnalyticAt ℂ F z :=
    X.analytic_transition c.val c.property d.val d.property z ⟨hz,hd⟩
  have hGX : d.val.symm w ∈ s.val.source := by rw [hx]; exact hs
  have hG : AnalyticAt ℂ G w :=
    X.analytic_transition d.val d.property s.val s.property w ⟨hw,hGX⟩
  have hF' := hF.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hG' := hG.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hFr : HasFDerivAt F (fderiv ℝ F z) z := hF'.differentiableAt.hasFDerivAt
  have hGr : HasFDerivAt G (fderiv ℝ G w) w := hG'.differentiableAt.hasFDerivAt
  have hev : (G ∘ F) =ᶠ[𝓝 z] H := by
    filter_upwards [(c.val.isOpen_inter_preimage_symm d.val.open_source).mem_nhds ⟨hz,hd⟩]
      with t ht
    change s.val (d.val.symm (d.val (c.val.symm t))) = s.val (c.val.symm t)
    rw [d.val.left_inv ht.2]
  have hderiv : fderiv ℝ H z = (fderiv ℝ G w).comp (fderiv ℝ F z) :=
    hev.fderiv_eq.symm.trans (hGr.comp z hFr).fderiv
  have hpositive : 0 ≤ (fderiv ℝ F z).det := by
    rw [hF'.fderiv]
    exact ComplexOrientationBasis.real_det_nonnegative (fderiv ℂ F z).toLinearMap
  rw [at_point X a c z hz x rfl, at_point X a d w hw x hx]
  change densityAt X a x (fderiv ℝ H z) (ComplexOrientationBasis.basis _) =
    |(fderiv ℝ F z).det| • densityAt X a x (fderiv ℝ G w) (ComplexOrientationBasis.basis _)
  rw [hderiv,densityAt_comp,abs_of_nonneg hpositive]
  exact ComplexOrientationBasis.evaluation (fderiv ℝ F z).toLinearMap (densityAt X a x (fderiv ℝ G w))

end CodexAIGC.IntegralChartDensity

#print axioms CodexAIGC.IntegralChartDensity.transform
end CodexAIGCIntegralChartDensityProof

section CodexAIGCIntegralPartitionRefinementProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace MeasureTheory
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.IntegralPartitionRefinement

variable (X : AnalyticManifold) (P Q : IntegrationPartition X)
  (a : CompactSmoothForm X (2 * X.dimension))

def weighted (c : Chart X) (w : X.space → ℝ) (z : Coordinates X) : ℂ :=
  (w (c.val.symm z) : ℂ) * coordinateTopIntegrand X c a.val z

def active (P : IntegrationPartition X) : Finset P.index :=
  (P.locallyFinite.finite_nonempty_inter_compact a.property).toFinset

private theorem weight_eq_zero (P : IntegrationPartition X) {i : P.index}
    (hi : i ∉ active X a P) (x : X.space)
    (hx : x ∈ smoothFormSupport X (2 * X.dimension) a.val) : P.weight i x = 0 := by
  by_contra h
  apply hi
  change i ∈ (P.locallyFinite.finite_nonempty_inter_compact a.property).toFinset
  rw [Set.Finite.mem_toFinset]
  exact ⟨x, subset_closure h, subset_closure hx⟩

private theorem active_sum (P : IntegrationPartition X) (x : X.space)
    (hx : x ∈ smoothFormSupport X (2 * X.dimension) a.val) :
    ∑ i ∈ active X a P, P.weight i x = 1 :=
  (hasSum_sum_of_ne_finset_zero (fun i hi => weight_eq_zero X a P hi x hx)).unique (P.sum_one x)

private theorem weighted_vanish (P : IntegrationPartition X) {i : P.index}
    (hi : i ∉ active X a P) :
    weighted X a (P.chart i) (P.weight i) = 0 := by
  funext z
  unfold weighted
  by_cases hz : z ∈ (P.chart i).val.target
  · by_cases ha : (P.chart i).val.symm z ∈ smoothFormSupport X (2 * X.dimension) a.val
    · rw [weight_eq_zero X a P hi _ ha, Complex.ofReal_zero, zero_mul]
      rfl
    · rw [IntegralChartDensity.zero_at_point X a.val _ z hz ha,mul_zero]
      rfl
  · rw [IntegralChartDensity.outside_chart X a.val _ z hz,mul_zero]
    rfl

private theorem weighted_refine (c : Chart X) (w : X.space → ℝ) :
    weighted X a c w = fun z =>
      ∑ j ∈ active X a Q, weighted X a c (fun y => w y * Q.weight j y) z := by
  funext z
  let x := c.val.symm z
  let A := coordinateTopIntegrand X c a.val z
  change (w x : ℂ) * A = ∑ j ∈ active X a Q, ((w x * Q.weight j x : ℝ) : ℂ) * A
  have hsum : (∑ j ∈ active X a Q, ((w x * Q.weight j x : ℝ) : ℂ) * A) =
      (w x : ℂ) * (∑ j ∈ active X a Q, (Q.weight j x : ℂ)) * A := by
    simp only [Complex.ofReal_mul,← Finset.sum_mul,← Finset.mul_sum]
  rw [hsum]
  by_cases hz : z ∈ c.val.target
  · by_cases hx : x ∈ smoothFormSupport X (2 * X.dimension) a.val
    · have h : (∑ j ∈ active X a Q, (Q.weight j x : ℂ)) = 1 := by
        exact_mod_cast active_sum X a Q x hx
      rw [h,mul_one]
    · change (w x : ℂ) * A = _
      have hA : A = 0 := IntegralChartDensity.zero_at_point X a.val c z hz hx
      rw [hA,mul_zero,mul_zero]
  · have hA : A = 0 := IntegralChartDensity.outside_chart X a.val c z hz
    rw [hA,mul_zero,mul_zero]

private theorem integrate_refine
    (hInt : ∀ i : P.index, ∀ j : Q.index,
      Integrable (weighted X a (P.chart i) (fun x => P.weight i x * Q.weight j x))) :
    integrateTopWith X P a.val =
      ∑ i ∈ active X a P, ∑ j ∈ active X a Q,
        ∫ z : Coordinates X, weighted X a (P.chart i) (fun x => P.weight i x * Q.weight j x) z := by
  classical
  unfold integrateTopWith
  change (∑' i : P.index, ∫ z : Coordinates X, weighted X a (P.chart i) (P.weight i) z) = _
  rw [tsum_eq_sum (fun i hi => by rw [weighted_vanish X a P hi]; simp)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [weighted_refine X Q a (P.chart i) (P.weight i)]
  exact integral_finsetSum _ (fun j _ => hInt i j)

theorem independent_of_overlap
    (hP : ∀ i : P.index, ∀ j : Q.index,
      Integrable (weighted X a (P.chart i) (fun x => P.weight i x * Q.weight j x)))
    (hQ : ∀ j : Q.index, ∀ i : P.index,
      Integrable (weighted X a (Q.chart j) (fun x => Q.weight j x * P.weight i x)))
    (hEq : ∀ i : P.index, ∀ j : Q.index,
      (∫ z : Coordinates X, weighted X a (P.chart i) (fun x => P.weight i x * Q.weight j x) z) =
      (∫ z : Coordinates X, weighted X a (Q.chart j) (fun x => Q.weight j x * P.weight i x) z)) :
    integrateTopWith X P a.val = integrateTopWith X Q a.val := by
  rw [integrate_refine X P Q a hP, integrate_refine X Q P a hQ, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => hEq i j))

end CodexAIGC.IntegralPartitionRefinement

#print axioms CodexAIGC.IntegralPartitionRefinement.independent_of_overlap
end CodexAIGCIntegralPartitionRefinementProof

section CodexAIGCIntegralOverlapProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace MeasureTheory
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.IntegralOverlap

open IntegralPartitionRefinement

variable (X : AnalyticManifold) (a : CompactSmoothForm X (2 * X.dimension))

private theorem vanish_off_overlap (c d : Chart X) (w v : X.space → ℝ)
    (hv : Function.support v ⊆ d.val.source) (z : Coordinates X)
    (hz : z ∉ (c.val.symm.trans d.val).source) :
    weighted X a c (fun x => w x * v x) z = 0 := by
  by_cases h : z ∈ c.val.target
  · have he : v (c.val.symm z) = 0 := by
      by_contra hn
      exact hz ⟨h,hv hn⟩
    simp only [weighted,he,mul_zero,Complex.ofReal_zero,zero_mul]
  · rw [weighted,IntegralChartDensity.outside_chart X a.val c z h,mul_zero]

set_option maxHeartbeats 400000 in
theorem integral_eq (c d : Chart X) (w v : X.space → ℝ)
    (hw : Function.support w ⊆ c.val.source) (hv : Function.support v ⊆ d.val.source) :
    (∫ z : Coordinates X, weighted X a c (fun x => w x * v x) z) =
      (∫ z : Coordinates X, weighted X a d (fun x => v x * w x) z) := by
  let T := c.val.symm.trans d.val
  let H := weighted X a c (fun x => w x * v x)
  let K := weighted X a d (fun x => v x * w x)
  have ht : T.target = (d.val.symm.trans c.val).source := by
    change T.symm.source = _
    dsimp only [T]
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hH (z : Coordinates X) (hz : z ∉ T.source) : H z = 0 :=
    vanish_off_overlap X a c d w v hv z hz
  have hK (z : Coordinates X) (hz : z ∉ T.target) : K z = 0 := by
    rw [ht] at hz
    exact vanish_off_overlap X a d c v w hw z hz
  have hdiff (z : Coordinates X) (hz : z ∈ T.source) :
      HasFDerivAt T (fderiv ℝ T z) z := by
    have h : AnalyticAt ℂ (fun u => d.val (c.val.symm u)) z :=
      X.analytic_transition c.val c.property d.val d.property z hz
    exact (h.differentiableAt.restrictScalars ℝ).hasFDerivAt
  have heq : EqOn H (fun z => |(fderiv ℝ T z).det| • K (T z)) T.source := by
    intro z hz
    have hc : z ∈ c.val.target := hz.1
    have hd : c.val.symm z ∈ d.val.source := hz.2
    have hsymm : d.val.symm (T z) = c.val.symm z := d.val.left_inv hd
    change (w (c.val.symm z) * v (c.val.symm z) : ℝ) • coordinateTopIntegrand X c a.val z =
      |(fderiv ℝ T z).det| • ((v (d.val.symm (T z)) * w (d.val.symm (T z)) : ℝ) •
        coordinateTopIntegrand X d a.val (T z))
    rw [IntegralChartDensity.transform X a.val c d z hc hd, hsymm, smul_smul, smul_smul]
    change ((w (c.val.symm z) * v (c.val.symm z)) * |(fderiv ℝ T z).det|) • _ =
      (|(fderiv ℝ T z).det| * (v (c.val.symm z) * w (c.val.symm z))) • _
    congr 1
    ring
  calc
    ∫ z, H z = ∫ z in T.source, H z := (setIntegral_eq_integral_of_forall_compl_eq_zero hH).symm
    _ = ∫ z in T.source, |(fderiv ℝ T z).det| • K (T z) :=
      setIntegral_congr_fun T.open_source.measurableSet heq
    _ = ∫ z in T.target, K z :=
      (integral_target_eq_integral_abs_det_fderiv_smul volume hdiff K).symm
    _ = ∫ z, K z := setIntegral_eq_integral_of_forall_compl_eq_zero hK

end CodexAIGC.IntegralOverlap

#print axioms CodexAIGC.IntegralOverlap.integral_eq
end CodexAIGCIntegralOverlapProof

section CodexAIGCSelectedIntegralDensityProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Bundle FiberBundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.ManifoldDifferentialForms

namespace CodexAIGC.SelectedIntegralDensity

variable (X : AnalyticManifold)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private abbrev V : Opens X.space := ⊤

private def pointInTop (d : Chart X) (z : Coordinates X) : V X :=
  ⟨d.val.symm z,Set.mem_univ _⟩

private theorem tangent_inverse_apply (y : V X) (v : Coordinates X) :
    tangentCoordinateInverse X (V X) y v = v := by
  let L := tangentCoordinateMap X (V X) y
  have hL : L = ContinuousLinearMap.id ℝ (Coordinates X) :=
    HolomorphicChartRealDictionary.coordinateMap_self X (V X) y
  let e := LinearEquiv.ofBijective L.toLinearMap (by
    change Function.Bijective L
    rw [hL]
    exact Function.bijective_id)
  have he : tangentCoordinateInverse X (V X) y = e.symm.toLinearMap := rfl
  have h := e.apply_symm_apply v
  change L (e.symm v) = v at h
  rw [hL] at h
  rw [he]
  exact h

set_option maxHeartbeats 370000 in
theorem selected_density (a : SmoothForms X ⊤ (2 * X.dimension)) (b : V X)
    (z : Coordinates X) (hz : z ∈ (selectedAtlasChart X b.val).val.target) :
    coordinateTopIntegrand X (selectedAtlasChart X b.val) a z =
      coefficientBundleCoefficients 𝓘(ℝ,Coordinates X) a b
        (pointInTop X (selectedAtlasChart X b.val) z) (positiveComplexRealBasis X) := by
  let d := selectedAtlasChart X b.val
  let y := pointInTop X d z
  let s := selectedAtlasChart X y.val
  have hy : y.val ∈ d.val.source := d.val.map_target hz
  have hys : y.val ∈ s.val.source := (Classical.choose_spec (X.covers y.val)).2
  have hc : y ∈ (chartAt (Coordinates X) b).source :=
    (HolomorphicChartRealDictionary.native_chart_source X (V X) b y).mpr hy
  have he : d.val y.val = z := d.val.right_inv hz
  let F := fun w : Coordinates X => s.val (d.val.symm w)
  have hF : AnalyticAt ℂ F z :=
    X.analytic_transition d.val d.property s.val s.property z ⟨hz,hys⟩
  have ht := HolomorphicChartRealDictionary.native_transition X (V X) b y hc
  change (trivializationAt (Coordinates X) (TangentSpace (𝓘(ℝ,Coordinates X))) b).symmL ℝ y =
    (fderiv ℂ F (d.val y.val)).restrictScalars ℝ at ht
  rw [he] at ht
  have hreal : (trivializationAt (Coordinates X) (TangentSpace (𝓘(ℝ,Coordinates X))) b).symmL ℝ y =
      fderiv ℝ F z :=
    ht.trans (hF.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv.symm
  unfold coordinateTopIntegrand
  rw [if_pos hz]
  change a y (fun j => tangentCoordinateInverse X ⊤ y ((fderiv ℝ F z) (positiveComplexRealBasis X j))) =
    (ContinuousAlternatingMap.inCoordinates
      (E₁ := TangentSpace (𝓘(ℝ,Coordinates X))) (E₂ := Bundle.Trivial (V X) ℂ)
      (Coordinates X) ℂ b y b y (a y)) (positiveComplexRealBasis X)
  have hu : (fun j => tangentCoordinateInverse X ⊤ y ((fderiv ℝ F z) (positiveComplexRealBasis X j))) =
      (fun j => (fderiv ℝ F z) (positiveComplexRealBasis X j)) :=
    funext (fun _ => tangent_inverse_apply X y _)
  rw [hu]
  unfold ContinuousAlternatingMap.inCoordinates
  rw [hreal]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe]
  exact (Trivialization.continuousLinearMapAt_apply_of_mem
    (R := ℝ) (Bundle.Trivial.trivialization (V X) ℂ) (by trivial) _).symm

theorem selected_continuous (a : SmoothForms X ⊤ (2 * X.dimension)) (b : V X) :
    ContinuousOn (coordinateTopIntegrand X (selectedAtlasChart X b.val) a)
      (selectedAtlasChart X b.val).val.target := by
  let d := selectedAtlasChart X b.val
  let I := 𝓘(ℝ,Coordinates X)
  let coeff := coefficientBundleCoefficients I a b
  have hcoeff : ContinuousOn coeff (extChartAt I b).source :=
    (coefficientBundleCoefficients_contMDiffOn I a b).continuousOn
  have hp : ContinuousOn (pointInTop X d) d.val.target := by
    rw [continuousOn_iff_continuous_restrict]
    exact ((continuousOn_iff_continuous_restrict.mp d.val.continuousOn_symm).subtype_mk _)
  have hm : MapsTo (pointInTop X d) d.val.target (extChartAt I b).source := by
    intro z hz
    rw [extChartAt_source]
    apply (HolomorphicChartRealDictionary.native_chart_source X (V X) b _).mpr
    exact d.val.map_target hz
  let ev (g : Coordinates X [⋀^Fin (2 * X.dimension)]→L[ℝ] ℂ) := g (positiveComplexRealBasis X)
  have he : Continuous ev := continuous_eval_const _
  apply (he.continuousOn.comp (hcoeff.comp hp hm) (mapsTo_univ _ _)).congr
  intro z hz
  exact selected_density X a b z hz


end CodexAIGC.SelectedIntegralDensity

#print axioms CodexAIGC.SelectedIntegralDensity.selected_continuous
end CodexAIGCSelectedIntegralDensityProof

section CodexAIGCIntegralDensityContinuityProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped ContDiff Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.IntegralDensityContinuity

variable (X : AnalyticManifold)

set_option maxHeartbeats 370000 in
theorem continuous_on (a : SmoothForms X ⊤ (2 * X.dimension)) (c : Chart X) :
    ContinuousOn (coordinateTopIntegrand X c a) c.val.target := by
  intro z hz
  let b : (⊤ : Opens X.space) := ⟨c.val.symm z,Set.mem_univ _⟩
  let d := selectedAtlasChart X b.val
  let F := fun w : Coordinates X => d.val (c.val.symm w)
  have hd : b.val ∈ d.val.source := (Classical.choose_spec (X.covers b.val)).2
  have hzD : F z ∈ d.val.target := d.val.map_source hd
  have hF : AnalyticAt ℂ F z :=
    X.analytic_transition c.val c.property d.val d.property z ⟨hz,hd⟩
  have hFR : ContDiffAt ℝ 1 F z := (hF.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hdet : ContinuousAt (fun w => |(fderiv ℝ F w).det|) z :=
    continuous_abs.continuousAt.comp (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hFR.continuousAt_fderiv one_ne_zero))
  have hval : ContinuousAt (fun w => coordinateTopIntegrand X d a (F w)) z :=
    ((SelectedIntegralDensity.selected_continuous X a b).continuousAt (d.val.open_target.mem_nhds hzD)).comp hF.continuousAt
  have he : coordinateTopIntegrand X c a =ᶠ[𝓝 z]
      (fun w => |(fderiv ℝ F w).det| • coordinateTopIntegrand X d a (F w)) := by
    filter_upwards [(c.val.isOpen_inter_preimage_symm d.val.open_source).mem_nhds ⟨hz,hd⟩]
      with w hw
    exact IntegralChartDensity.transform X a c d w hw.1 hw.2
  exact ((hdet.smul hval).congr_of_eventuallyEq he).continuousWithinAt

end CodexAIGC.IntegralDensityContinuity

#print axioms CodexAIGC.IntegralDensityContinuity.continuous_on
end CodexAIGCIntegralDensityContinuityProof

section CodexAIGCIntegralPartitionIndependenceProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace MeasureTheory
open scoped Topology Manifold ContDiff
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.IntegralPartitionIndependence

open IntegralPartitionRefinement

variable (X : AnalyticManifold) (a : CompactSmoothForm X (2 * X.dimension))

set_option maxHeartbeats 420000 in
theorem integrable_weighted (c : Chart X) (w : X.space → ℝ) (hw : Continuous w)
    (hk : IsCompact (closure (Function.support w)))
    (hc : closure (Function.support w) ⊆ c.val.source) :
    Integrable (weighted X a c w) := by
  let K := c.val '' closure (Function.support w)
  have hK : IsCompact K := hk.image_of_continuousOn (c.val.continuousOn.mono hc)
  have hs : K ⊆ c.val.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact c.val.map_source (hc hx)
  have hsup : Function.support (weighted X a c w) ⊆ K := by
    intro z hz
    have hzt : z ∈ c.val.target := by
      by_contra hn
      exact hz (by simp only [weighted,IntegralChartDensity.outside_chart X a.val c z hn,mul_zero])
    have hzW : w (c.val.symm z) ≠ 0 := by
      intro he
      exact hz (by simp only [weighted,he,Complex.ofReal_zero,zero_mul])
    exact ⟨_,subset_closure hzW,c.val.right_inv hzt⟩
  have hloc : ContinuousOn (weighted X a c w) c.val.target := by
    have hW : ContinuousOn (fun z => (w (c.val.symm z) : ℂ)) c.val.target :=
      (Complex.continuous_ofReal.comp hw).comp_continuousOn c.val.continuousOn_symm
    exact hW.mul (IntegralDensityContinuity.continuous_on X a.val c)
  have hglob : Continuous (weighted X a c w) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases ht : z ∈ c.val.target
    · exact hloc.continuousAt (c.val.open_target.mem_nhds ht)
    · have hKz : z ∉ K := fun hz => ht (hs hz)
      have hf : weighted X a c w =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hKz] with x hnot
        by_contra hn
        exact hnot (hsup hn)
      have hzero : ContinuousAt (fun _ : Coordinates X => (0 : ℂ)) z := continuousAt_const
      exact hzero.congr_of_eventuallyEq hf
  exact hglob.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset isClosed_closure (closure_minimal hsup hK.isClosed))

private theorem integrable_pair (P Q : IntegrationPartition X) (i : P.index) (j : Q.index) :
    Integrable (weighted X a (P.chart i) (fun x => P.weight i x * Q.weight j x)) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  have h : closure (Function.support (fun x => P.weight i x * Q.weight j x)) ⊆
      closure (Function.support (P.weight i)) := by
    apply closure_mono
    intro x hx hz
    exact hx (by change P.weight i x * Q.weight j x = 0; rw [hz,zero_mul])
  exact integrable_weighted X a (P.chart i) _ ((P.smooth i).continuous.mul (Q.smooth j).continuous)
    ((P.compact i).of_isClosed_subset isClosed_closure h) (h.trans (P.subordinate i))

theorem integrateTop_independent (P Q : IntegrationPartition X) :
    integrateTopWith X P a.val = integrateTopWith X Q a.val := by
  apply independent_of_overlap X P Q a (integrable_pair X a P Q) (integrable_pair X a Q P)
  intro i j
  exact IntegralOverlap.integral_eq X a (P.chart i) (Q.chart j) (P.weight i) (Q.weight j)
    (subset_closure.trans (P.subordinate i)) (subset_closure.trans (Q.subordinate j))

end CodexAIGC.IntegralPartitionIndependence

#print axioms CodexAIGC.IntegralPartitionIndependence.integrateTop_independent
end CodexAIGCIntegralPartitionIndependenceProof

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open TopologicalSpace

theorem integrateTop_independent (X : AnalyticManifold) (P Q : IntegrationPartition X)
    (a : CompactSmoothForm X (2*X.dimension)) :
    integrateTopWith X P a.val = integrateTopWith X Q a.val := CodexAIGC.IntegralPartitionIndependence.integrateTop_independent X a P Q

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.integrateTop_independent

section CodexAIGCEuclideanCompactStokesProof
set_option autoImplicit false
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Convolution ContDiff Topology

namespace CodexAIGC.EuclideanCompactStokes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [IsLocallyFiniteMeasure μ] [SFinite μ]
  [IsAddLeftInvariant μ] [IsNegInvariant μ]

private theorem convolution_one (g : E → F) (x : E) :
    ((fun _ : E => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x = ∫ y, g y ∂μ := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, one_smul]
  exact integral_sub_left_eq_self g μ x

/-- Translation invariance, differentiated using the compactly supported convolution rule. -/
theorem integral_direction (f : E → F) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    (v : E) : (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  let c : E → ℝ := fun _ => 1
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hc : LocallyIntegrable c μ := locallyIntegrable_const 1
  have hconst : (c ⋆[L, μ] f) = fun _ => ∫ x, f x ∂μ := funext (convolution_one (μ := μ) f)
  have hd := hk.hasFDerivAt_convolution_right L hc hf (0 : E)
  rw [hconst] at hd
  have hz : ((c ⋆[L.precompR E, μ] fderiv ℝ f) (0 : E)) = 0 :=
    hd.unique (hasFDerivAt_const (∫ x, f x ∂μ) (0 : E))
  have hv := DFunLike.congr_fun hz v
  rw [convolution_precompR_apply L hc (hk.fderiv ℝ) (hf.continuous_fderiv one_ne_zero)] at hv
  exact (convolution_one (μ := μ) (fun x => fderiv ℝ f x v) (0 : E)).symm.trans hv

variable {n : ℕ}

set_option maxHeartbeats 560000 in
theorem integral_extDeriv (a : E → E [⋀^Fin n]→L[ℝ] F) (ha : ContDiff ℝ 1 a)
    (hk : HasCompactSupport a) (v : Fin (n + 1) → E) :
    (∫ x, extDeriv a x v ∂μ) = 0 := by
  classical
  let b (i : Fin (n + 1)) (x : E) := a x (i.removeNth v)
  have hb (i : Fin (n + 1)) : ContDiff ℝ 1 (b i) :=
    (ContinuousAlternatingMap.apply ℝ E F (i.removeNth v)).contDiff.comp ha
  have hkb (i : Fin (n + 1)) : HasCompactSupport (b i) := by
    apply HasCompactSupport.intro hk.isCompact
    intro x hx
    have hz : a x = 0 := by
      by_contra hn
      exact hx (subset_tsupport _ hn)
    change a x (i.removeNth v) = 0
    rw [hz]
    rfl
  have he (x : E) :
      extDeriv a x v = ∑ i : Fin (n + 1), (-1 : ℝ)^i.val • fderiv ℝ (b i) x (v i) := by
    have h := extDeriv_apply (ha.differentiable one_ne_zero x) v
    simpa only [← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,b] using h
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_smul, integral_direction _ (hb _) (hkb _), smul_zero] <;> simp
  · intro i _
    exact ((hb i).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hkb i).fderiv_apply ℝ (v i)) |>.smul _

end CodexAIGC.EuclideanCompactStokes

#print axioms CodexAIGC.EuclideanCompactStokes.integral_direction
#print axioms CodexAIGC.EuclideanCompactStokes.integral_extDeriv
end CodexAIGCEuclideanCompactStokesProof

section CodexAIGCStokesChartCoefficientsProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Bundle FiberBundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.ManifoldDifferentialForms

namespace CodexAIGC.StokesChartCoefficients

variable (X : AnalyticManifold)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

abbrev TopOpen : Opens X.space := ⊤

abbrev chart (b : TopOpen X) : Chart X := selectedAtlasChart X b.val

def point (b : TopOpen X) (z : Coordinates X) : TopOpen X :=
  ⟨(chart X b).val.symm z,mem_univ _⟩

theorem target_eq (b : TopOpen X) :
    (extChartAt 𝓘(ℝ,Coordinates X) b).target = (chart X b).val.target := by
  rw [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id,
    ModelWithCorners.range_eq_univ, inter_univ, HolomorphicChartRealDictionary.native_chart]
  let e := (chart X b).val
  change (e.subtypeRestr ⟨b⟩).target = e.target
  apply Subset.antisymm (e.subtypeRestr_target_subset ⟨b⟩)
  intro z hz
  let y := point X b z
  have hy : y.val ∈ e.source := e.map_target hz
  have h := e.map_subtype_source ⟨b⟩ (x := y) hy
  change e (e.symm z) ∈ _ at h
  rw [e.right_inv hz] at h
  exact h

private theorem inverse_eq (b : TopOpen X) {z : Coordinates X} (hz : z ∈ (chart X b).val.target) :
    (extChartAt 𝓘(ℝ,Coordinates X) b).symm z = point X b z := by
  have hz' : z ∈ (chartAt (Coordinates X) b).target := by
    rw [← target_eq X b] at hz
    simpa only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id,
      ModelWithCorners.range_eq_univ, inter_univ] using hz
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq]
  exact Subtype.ext (HolomorphicChartRealDictionary.native_chart_symm X (TopOpen X) b z hz')

theorem chart_coefficients (p : ℕ) (a : SmoothForms X ⊤ p) (b : TopOpen X) {z : Coordinates X}
    (hz : z ∈ (chart X b).val.target) :
    coefficientChartCoefficients 𝓘(ℝ,Coordinates X) a b z =
      coefficientBundleCoefficients 𝓘(ℝ,Coordinates X) a b (point X b z) := by
  unfold coefficientChartCoefficients
  rw [Function.comp_apply, inverse_eq X b hz]

set_option maxHeartbeats 340000 in
theorem coefficients_zero_iff (p : ℕ) (a : SmoothForms X ⊤ p) (b : TopOpen X)
    {z : Coordinates X} (hz : z ∈ (chart X b).val.target) :
    coefficientChartCoefficients 𝓘(ℝ,Coordinates X) a b z = 0 ↔ a (point X b z) = 0 := by
  let I := 𝓘(ℝ,Coordinates X)
  let y := point X b z
  let T := coefficientFormTrivialization I ℂ p b
  letI : T.IsLinear ℝ := by
    dsimp only [T, coefficientFormTrivialization]
    infer_instance
  have hy : y ∈ T.baseSet := by
    change y ∈ (coefficientFormTrivialization I ℂ p b).baseSet
    rw [coefficientFormTrivialization_baseSet, extChartAt_source]
    exact (HolomorphicChartRealDictionary.native_chart_source X (TopOpen X) b y).mpr
      ((chart X b).val.map_target hz)
  let L := T.continuousLinearEquivAt ℝ y hy
  have he : L (a y) = coefficientBundleCoefficients I a b y := rfl
  rw [chart_coefficients X p a b hz, ← he]
  constructor
  · intro h
    apply L.injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

theorem derivative_coefficients (p : ℕ) (a : SmoothForms X ⊤ p) (b : TopOpen X)
    {z : Coordinates X} (hz : z ∈ (chart X b).val.target) :
    coefficientChartCoefficients 𝓘(ℝ,Coordinates X) (smoothD X ⊤ p a) b z =
      extDerivWithin (coefficientChartCoefficients 𝓘(ℝ,Coordinates X) a b)
        (chart X b).val.target z := by
  have hm := complexChartCoefficients_exteriorDerivative 𝓘(ℝ,Coordinates X) a b z
    ((target_eq X b).symm ▸ hz)
  rw [target_eq X b] at hm
  exact hm

end CodexAIGC.StokesChartCoefficients

#print axioms CodexAIGC.StokesChartCoefficients.coefficients_zero_iff
#print axioms CodexAIGC.StokesChartCoefficients.derivative_coefficients
end CodexAIGCStokesChartCoefficientsProof

section CodexAIGCStokesCompactCoefficientsProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace Function
open scoped Manifold ContDiff Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.ManifoldDifferentialForms

namespace CodexAIGC.StokesCompactCoefficients

open StokesChartCoefficients

variable (X : AnalyticManifold)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private abbrev coeff (p : ℕ) (a : SmoothForms X ⊤ p) (b : TopOpen X) :=
  coefficientChartCoefficients 𝓘(ℝ,Coordinates X) a b

set_option maxHeartbeats 360000 in
theorem derivative_support (p : ℕ) (a : SmoothForms X ⊤ p) :
    closure (smoothFormSupport X (p + 1) (smoothD X ⊤ p a)) ⊆
      closure (smoothFormSupport X p a) := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  let b : TopOpen X := ⟨x, mem_univ _⟩
  let d := chart X b
  let z := d.val x
  have hb : x ∈ d.val.source := (Classical.choose_spec (X.covers x)).2
  have hz : z ∈ d.val.target := d.val.map_source hb
  let K := closure (smoothFormSupport X p a)
  have hK : d.val.symm z ∉ K := by
    rw [d.val.left_inv hb]
    exact h
  have hn : coeff X p a b =ᶠ[𝓝 z] (fun _ => 0) := by
    have hmem : ∀ᶠ w in 𝓝 z, d.val.symm w ∈ Kᶜ :=
      (d.val.symm.continuousAt hz).tendsto.eventually
        (isClosed_closure.isOpen_compl.mem_nhds hK)
    filter_upwards [d.val.open_target.mem_nhds hz,hmem] with w hw hwK
    apply (coefficients_zero_iff X p a b hw).mpr
    by_contra hne
    exact hwK (subset_closure hne)
  have hd : coeff X (p + 1) (smoothD X ⊤ p a) b z = 0 := by
    have he := derivative_coefficients X p a b hz
    change coeff X (p + 1) (smoothD X ⊤ p a) b z =
      extDerivWithin (coeff X p a b) d.val.target z at he
    rw [he, hn.extDerivWithin_eq_nhds]
    simp only [extDerivWithin, fderivWithin_const_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin, map_zero]
  have ha0 := (coefficients_zero_iff X (p + 1) (smoothD X ⊤ p a) b hz).mp hd
  have hy : point X b z = b := Subtype.ext (d.val.left_inv hb)
  apply hx
  exact Eq.subst (motive := fun y => smoothD X ⊤ p a y = 0) hy ha0

def derivativeCompact (p : ℕ) (a : CompactSmoothForm X p) : CompactSmoothForm X (p + 1) :=
  ⟨smoothD X ⊤ p a.val,
    a.property.of_isClosed_subset isClosed_closure (derivative_support X p a.val)⟩

def extend (p : ℕ) (a : SmoothForms X ⊤ p) (b : TopOpen X) :
    Coordinates X → Coordinates X [⋀^Fin p]→L[ℝ] ℂ :=
  (chart X b).val.target.indicator (coeff X p a b)

theorem extend_eq (p : ℕ) (a : SmoothForms X ⊤ p) (b : TopOpen X)
    {z : Coordinates X} (hz : z ∈ (chart X b).val.target) :
    extend X p a b z = coeff X p a b z :=
  indicator_of_mem hz _

set_option maxHeartbeats 460000 in
theorem extend_compact_smooth (p : ℕ) (a : CompactSmoothForm X p) (b : TopOpen X)
    (hChart : closure (smoothFormSupport X p a.val) ⊆ (chart X b).val.source) :
    HasCompactSupport (extend X p a.val b) ∧ ContDiff ℝ ∞ (extend X p a.val b) ∧
      tsupport (extend X p a.val b) ⊆ (chart X b).val.target := by
  let d := chart X b
  let K := d.val '' closure (smoothFormSupport X p a.val)
  have hK : IsCompact K := a.property.image_of_continuousOn (d.val.continuousOn.mono hChart)
  have hKt : K ⊆ d.val.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact d.val.map_source (hChart hx)
  have hSupp : Function.support (extend X p a.val b) ⊆ K := by
    intro z hz
    have hzt : z ∈ d.val.target := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    have hzne : coeff X p a.val b z ≠ 0 := by
      intro h
      exact hz ((extend_eq X p a.val b hzt).trans h)
    have hzA : d.val.symm z ∈ smoothFormSupport X p a.val := by
      intro h
      exact hzne ((coefficients_zero_iff X p a.val b hzt).mpr h)
    exact ⟨_,subset_closure hzA,d.val.right_inv hzt⟩
  have hSupp' := closure_minimal hSupp hK.isClosed
  refine ⟨hK.of_isClosed_subset isClosed_closure hSupp',?_,hSupp'.trans hKt⟩
  have hc := coefficientChartCoefficients_contDiffOn 𝓘(ℝ,Coordinates X) a.val b
  rw [target_eq X b] at hc
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ d.val.target
  · have hEq : extend X p a.val b =ᶠ[𝓝 z] coeff X p a.val b := by
      filter_upwards [d.val.open_target.mem_nhds hz] with w hw
      exact extend_eq X p a.val b hw
    exact (hc.contDiffAt (d.val.open_target.mem_nhds hz)).congr_of_eventuallyEq hEq
  · have hnot : z ∉ K := fun h => hz (hKt h)
    have hEq : extend X p a.val b =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with w hw
      by_contra hne
      exact hw (hSupp hne)
    exact contDiffAt_const.congr_of_eventuallyEq hEq

theorem extend_derivative (p : ℕ) (a : SmoothForms X ⊤ p) (b : TopOpen X) {z : Coordinates X}
    (hz : z ∈ (chart X b).val.target) :
    coeff X (p + 1) (smoothD X ⊤ p a) b z = extDeriv (extend X p a b) z := by
  let d := chart X b
  have hn : extend X p a b =ᶠ[𝓝 z] coeff X p a b := by
    filter_upwards [d.val.open_target.mem_nhds hz] with w hw
    exact extend_eq X p a b hw
  calc
    _ = extDerivWithin (coeff X p a b) d.val.target z := derivative_coefficients X p a b hz
    _ = extDeriv (coeff X p a b) z := by
      unfold extDerivWithin extDeriv
      rw [fderivWithin_of_mem_nhds (d.val.open_target.mem_nhds hz)]
    _ = _ := (hn.extDeriv.self_of_nhds).symm

end CodexAIGC.StokesCompactCoefficients

#print axioms CodexAIGC.StokesCompactCoefficients.derivative_support
#print axioms CodexAIGC.StokesCompactCoefficients.extend_compact_smooth
#print axioms CodexAIGC.StokesCompactCoefficients.extend_derivative
end CodexAIGCStokesCompactCoefficientsProof

section CodexAIGCStokesChartIntegrandProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Bundle FiberBundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.ManifoldDifferentialForms

namespace CodexAIGC.StokesChartIntegrand

variable (X : AnalyticManifold)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

theorem integrand_eq (a : SmoothForms X ⊤ (2 * X.dimension)) (b : StokesChartCoefficients.TopOpen X)
    (z : Coordinates X) (hz : z ∈ (StokesChartCoefficients.chart X b).val.target) :
    coordinateTopIntegrand X (StokesChartCoefficients.chart X b) a z =
      coefficientChartCoefficients 𝓘(ℝ,Coordinates X) a b z (positiveComplexRealBasis X) := by
  rw [StokesChartCoefficients.chart_coefficients X _ a b hz]
  exact CodexAIGC.SelectedIntegralDensity.selected_density X a b z hz

end CodexAIGC.StokesChartIntegrand

#print axioms CodexAIGC.StokesChartIntegrand.integrand_eq
end CodexAIGCStokesChartIntegrandProof

section CodexAIGCStokesIntegralLocalizationProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace MeasureTheory
open scoped Topology Manifold ContDiff
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.StokesIntegralLocalization

open IntegralPartitionRefinement

variable (X : AnalyticManifold) (P : IntegrationPartition X)
  (a : CompactSmoothForm X (2 * X.dimension))

private theorem weight_outside_active {i : P.index}
    (hi : i ∉ active X a P) {x : X.space}
    (hx : x ∈ smoothFormSupport X (2 * X.dimension) a.val) :
    P.weight i x = 0 := by
  by_contra h
  apply hi
  change i ∈ (P.locallyFinite.finite_nonempty_inter_compact a.property).toFinset
  rw [Set.Finite.mem_toFinset]
  exact ⟨x, subset_closure h, subset_closure hx⟩

private theorem weight_total {x : X.space}
    (hx : x ∈ smoothFormSupport X (2 * X.dimension) a.val) :
    (∑ i ∈ active X a P, P.weight i x) = 1 :=
  (hasSum_sum_of_ne_finset_zero (fun _ hi => weight_outside_active X P a hi hx)).unique (P.sum_one x)

theorem term_eq_zero {i : P.index} (hi : i ∉ active X a P) :
    weighted X a (P.chart i) (P.weight i) = 0 := by
  funext z
  let c := P.chart i
  change (P.weight i (c.val.symm z) : ℂ) * coordinateTopIntegrand X c a.val z = 0
  by_cases hz : z ∈ c.val.target
  · by_cases hx : c.val.symm z ∈ smoothFormSupport X (2 * X.dimension) a.val
    · simp only [
        weight_outside_active X P a hi hx, Complex.ofReal_zero, zero_mul]
    · simp only [IntegralChartDensity.zero_at_point X a.val c z hz hx, mul_zero]
  · simp only [IntegralChartDensity.outside_chart X a.val c z hz, mul_zero]

theorem summable (P : IntegrationPartition X) (a : CompactSmoothForm X (2 * X.dimension)) :
    Summable (fun i : P.index => ∫ z : Coordinates X, weighted X a (P.chart i) (P.weight i) z) :=
  (hasSum_sum_of_ne_finset_zero (s := active X a P)
    (fun i hi => by rw [term_eq_zero X P a hi]; simp)).summable

private theorem remove_cutoff (c : Chart X) (w v : X.space → ℝ)
    (hv : EqOn v 1 (closure (smoothFormSupport X (2 * X.dimension) a.val))) :
    weighted X a c (fun x => w x * v x) = weighted X a c w := by
  funext z
  by_cases hz : z ∈ c.val.target
  · by_cases hx : c.val.symm z ∈ smoothFormSupport X (2 * X.dimension) a.val
    · simp only [weighted, show v (c.val.symm z) = 1 from hv (subset_closure hx), mul_one]
    · simp only [weighted, IntegralChartDensity.zero_at_point X a.val c z hz hx, mul_zero]
  · simp only [weighted, IntegralChartDensity.outside_chart X a.val c z hz, mul_zero]

set_option maxHeartbeats 520000 in
theorem chart_integral (c : Chart X)
    (h : closure (smoothFormSupport X (2 * X.dimension) a.val) ⊆ c.val.source) :
    integrateTop X a.val = ∫ z : Coordinates X, coordinateTopIntegrand X c a.val z := by
  classical
  letI := atlasChartedSpace X
  letI : LocallyCompactSpace X.space := ChartedSpace.locallyCompactSpace (Coordinates X) X.space
  obtain ⟨v,hv,hvk,hvc,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    a.property c.val.open_source h
  let P := integrationPartition X
  let A := active X a P
  let g (i : P.index) := weighted X a c (fun x => v x * P.weight i x)
  have hInt (i : P.index) : Integrable (g i) := by
    letI := atlasRealManifold X
    have hs : closure (Function.support (fun x => v x * P.weight i x)) ⊆ tsupport v := by
      apply closure_mono
      intro x hx hz
      exact hx (by change v x * P.weight i x = 0; simp only [show v x = 0 from hz, zero_mul])
    exact IntegralPartitionIndependence.integrable_weighted X a c _
      (v.continuous.mul ((P.smooth i).continuous))
      (hvk.of_isClosed_subset isClosed_closure hs) (hs.trans hvc)
  have hGrid (z : Coordinates X) :
      (∑ i ∈ A, g i z) = coordinateTopIntegrand X c a.val z := by
    let x := c.val.symm z
    let H := coordinateTopIntegrand X c a.val z
    change (∑ i ∈ A, ((v x * P.weight i x : ℝ) : ℂ) * H) = H
    by_cases hz : z ∈ c.val.target
    · by_cases hx : x ∈ smoothFormSupport X (2 * X.dimension) a.val
      · have hs : (∑ i ∈ A, (P.weight i x : ℂ)) = 1 := by
          exact_mod_cast weight_total X P a hx
        simp only [show v x = 1 from hv (subset_closure hx), one_mul, ← Finset.sum_mul, hs]
      · simp [show H = 0 from IntegralChartDensity.zero_at_point X a.val c z hz hx]
    · simp [show H = 0 from IntegralChartDensity.outside_chart X a.val c z hz]
  change (∑' i : P.index, ∫ z : Coordinates X, weighted X a (P.chart i) (P.weight i) z) = _
  rw [tsum_eq_sum (s := A) (fun i hi => by rw [term_eq_zero X P a hi]; simp)]
  calc
    _ = ∑ i ∈ A, ∫ z : Coordinates X, g i z := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← remove_cutoff X a (P.chart i) (P.weight i) v hv]
      exact IntegralOverlap.integral_eq X a (P.chart i) c (P.weight i) v
        (subset_closure.trans (P.subordinate i)) (subset_closure.trans hvc)
    _ = ∫ z : Coordinates X, ∑ i ∈ A, g i z :=
      (integral_finsetSum _ (fun i _ => hInt i)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall hGrid)

end CodexAIGC.StokesIntegralLocalization

#print axioms CodexAIGC.StokesIntegralLocalization.chart_integral
end CodexAIGCStokesIntegralLocalizationProof

section CodexAIGCStokesIntegralAdditivityProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace MeasureTheory
open scoped Topology Manifold ContDiff
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.StokesIntegralAdditivity

open IntegralPartitionRefinement StokesIntegralLocalization

variable (X : AnalyticManifold)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

private theorem density_add (c : Chart X) (a b : SmoothForms X ⊤ (2 * X.dimension))
    (z : Coordinates X) :
    coordinateTopIntegrand X c (a + b) z =
      coordinateTopIntegrand X c a z + coordinateTopIntegrand X c b z := by
  unfold coordinateTopIntegrand
  by_cases hz : z ∈ c.val.target
  · simp only [if_pos hz]
    rfl
  · simp only [if_neg hz, add_zero]

private theorem integral_add_terms (P : IntegrationPartition X)
    (a b : CompactSmoothForm X (2 * X.dimension)) (i : P.index) :
    (∫ z : Coordinates X, weighted X (a + b) (P.chart i) (P.weight i) z) =
      (∫ z : Coordinates X, weighted X a (P.chart i) (P.weight i) z) +
      (∫ z : Coordinates X, weighted X b (P.chart i) (P.weight i) z) := by
  have he : weighted X (a + b) (P.chart i) (P.weight i) =
      weighted X a (P.chart i) (P.weight i) + weighted X b (P.chart i) (P.weight i) := by
    funext z
    simp only [weighted, Submodule.coe_add, density_add X, Pi.add_apply, mul_add]
  have hInt (f : CompactSmoothForm X (2 * X.dimension)) :
      Integrable (weighted X f (P.chart i) (P.weight i)) :=
    IntegralPartitionIndependence.integrable_weighted X f (P.chart i) _
      (P.smooth i).continuous (P.compact i) (P.subordinate i)
  rw [he]
  exact integral_add (hInt a) (hInt b)

theorem integrateTop_add (a b : CompactSmoothForm X (2 * X.dimension)) :
    integrateTop X (a + b).val = integrateTop X a.val + integrateTop X b.val := by
  let P := integrationPartition X
  change (∑' i : P.index, ∫ z : Coordinates X, weighted X (a + b) (P.chart i) (P.weight i) z) =
    (∑' i : P.index, ∫ z : Coordinates X, weighted X a (P.chart i) (P.weight i) z) +
    (∑' i : P.index, ∫ z : Coordinates X, weighted X b (P.chart i) (P.weight i) z)
  simp only [integral_add_terms X P a b]
  exact (summable X P a).tsum_add (summable X P b)

def compactIntegral : CompactSmoothForm X (2 * X.dimension) →+ ℂ where
  toFun a := integrateTop X a.val
  map_add' := integrateTop_add X
  map_zero' := by
    have h := integrateTop_add X 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

end CodexAIGC.StokesIntegralAdditivity

#print axioms CodexAIGC.StokesIntegralAdditivity.compactIntegral
end CodexAIGCStokesIntegralAdditivityProof

section CodexAIGCStokesSelectedPartitionProof
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.StokesSelectedPartition

theorem exists_selected_partition (X : AnalyticManifold) :
    ∃ P : IntegrationPartition X, ∃ b : P.index → (⊤ : Opens X.space),
      ∀ i, P.chart i = selectedAtlasChart X (b i).val := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI : LocallyCompactSpace X.space := ChartedSpace.locallyCompactSpace (Coordinates X) X.space
  letI : SigmaCompactSpace X.space := by infer_instance
  have hU (x : X.space) : (selectedAtlasChart X x).val.source ∈ nhds x :=
    (selectedAtlasChart X x).val.open_source.mem_nhds (Classical.choose_spec (X.covers x)).2
  obtain ⟨ι,f,hf⟩ := SmoothBumpCovering.exists_isSubordinate (𝓘(ℝ, Coordinates X))
    isClosed_univ (fun x _ => hU x)
  letI : Encodable ι := f.locallyFinite.encodable (fun i => (f i).nonempty_support)
  let rho := f.toSmoothPartitionOfUnity
  refine ⟨{
    index := ι
    countable := inferInstance
    chart := fun i => selectedAtlasChart X (f.c i)
    weight := fun i => rho i
    smooth := fun i => (rho i).contMDiff
    nonnegative := fun i x => rho.nonneg i x
    compact := ?_
    subordinate := hf.toSmoothPartitionOfUnity
    locallyFinite := rho.toPartitionOfUnity.locallyFinite_tsupport
    sum_one := ?_ }, fun i => ⟨f.c i, mem_univ _⟩, fun _ => rfl⟩
  · intro i
    have hk : IsCompact (tsupport (f i)) := (f i).hasCompactSupport
    exact hk.of_isClosed_subset isClosed_closure
      (closure_mono (f.support_toSmoothPartitionOfUnity_subset i))
  · intro x
    have hs : HasSum (fun i => rho i x) (∑ i ∈ rho.finsupport x, rho i x) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by
        by_contra hn
        exact hi ((rho.mem_finsupport x).2 hn))
    simpa only [rho.sum_finsupport x (Set.mem_univ x)] using hs


end CodexAIGC.StokesSelectedPartition

#print axioms CodexAIGC.StokesSelectedPartition.exists_selected_partition
end CodexAIGCStokesSelectedPartitionProof

section CodexAIGCStokesCoordinateIntegralProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.ManifoldDifferentialForms

namespace CodexAIGC.StokesCoordinateIntegral

open StokesChartCoefficients StokesCompactCoefficients

variable (X : AnalyticManifold)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

def castForm {q r : ℕ} (h : q = r) (a : SmoothForms X ⊤ q) : SmoothForms X ⊤ r :=
  Eq.mp (congrArg (fun s => SmoothForms X ⊤ s) h) a

def castCompact {q r : ℕ} (h : q = r) (a : CompactSmoothForm X q) : CompactSmoothForm X r :=
  ⟨castForm X h a.val, by subst r; exact a.property⟩

theorem castCompact_val {q r : ℕ} (h : q = r) (a : CompactSmoothForm X q) :
    (castCompact X h a).val = castForm X h a.val := rfl

theorem cast_support {q r : ℕ} (h : q = r) (a : SmoothForms X ⊤ q) :
    smoothFormSupport X r (castForm X h a) = smoothFormSupport X q a := by
  subst r
  rfl

theorem cast_sum {q r : ℕ} (h : q = r) {ι : Type} (s : Finset ι)
    (a : ι → SmoothForms X ⊤ q) :
    castForm X h (∑ i ∈ s, a i) = ∑ i ∈ s, castForm X h (a i) := by
  subst r
  rfl

theorem coeff_cast {q r : ℕ} (h : q = r) (a : SmoothForms X ⊤ q)
    (b : TopOpen X) (z : Coordinates X) (v : Fin r → Coordinates X) :
    coefficientChartCoefficients 𝓘(ℝ,Coordinates X) (castForm X h a) b z v =
      coefficientChartCoefficients 𝓘(ℝ,Coordinates X) a b z (fun i => v (Fin.cast h i)) := by
  subst r
  rfl

set_option maxHeartbeats 530000 in
theorem integral_derivative (p : ℕ) (h : p + 1 = 2 * X.dimension)
    (a : CompactSmoothForm X p) (b : TopOpen X)
    (ha : closure (smoothFormSupport X p a.val) ⊆ (chart X b).val.source) :
    (∫ z : Coordinates X, coordinateTopIntegrand X (chart X b)
      (castForm X h (smoothD X ⊤ p a.val)) z) = 0 := by
  let c := chart X b
  let eta := extend X p a.val b
  let v : Fin (p + 1) → Coordinates X := fun i => positiveComplexRealBasis X (Fin.cast h i)
  obtain ⟨hk,hsm,hs⟩ := extend_compact_smooth X p a b ha
  have he (z : Coordinates X) :
      coordinateTopIntegrand X c (castForm X h (smoothD X ⊤ p a.val)) z = extDeriv eta z v := by
    by_cases hz : z ∈ c.val.target
    · change coordinateTopIntegrand X (chart X b) (castForm X h (smoothD X ⊤ p a.val)) z =
        extDeriv (extend X p a.val b) z v
      rw [StokesChartIntegrand.integrand_eq X _ b z hz, coeff_cast X h]
      exact DFunLike.congr_fun (extend_derivative X p a.val b hz) v
    · rw [IntegralChartDensity.outside_chart X _ c z hz]
      have hη : fderiv ℝ eta z = 0 := fderiv_of_notMem_tsupport ℝ (fun hz' => hz (hs hz'))
      have hzero : extDeriv eta z = 0 := by
        simp only [extDeriv, hη, ContinuousAlternatingMap.alternatizeUncurryFin, map_zero]
      rw [hzero] <;> rfl
  change (∫ z : Coordinates X, coordinateTopIntegrand X c
    (castForm X h (smoothD X ⊤ p a.val)) z) = 0
  simp_rw [he]
  exact EuclideanCompactStokes.integral_extDeriv (μ := volume) eta (hsm.of_le (by simp)) hk v

end CodexAIGC.StokesCoordinateIntegral

#print axioms CodexAIGC.StokesCoordinateIntegral.integral_derivative
end CodexAIGCStokesCoordinateIntegralProof

section CodexAIGCCompactSmoothPartitionSplitProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set TopologicalSpace
open scoped Manifold ContDiff
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.CompactSmoothPartitionSplit

variable (X : AnalyticManifold) (P : IntegrationPartition X) (p : ℕ)

local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

/-- A partition weight acts on a smooth form as a real scalar in every fibre. -/
def cut (a : SmoothForms X ⊤ p) (i : P.index) : SmoothForms X ⊤ p :=
  ⟨fun y => P.weight i y.val • a y,
    ((P.smooth i).comp contMDiff_subtype_val).smul_section a.contMDiff⟩

theorem support_subset (a : SmoothForms X ⊤ p) (i : P.index) :
    closure (smoothFormSupport X p (cut X P p a i)) ⊆
      closure (Function.support (P.weight i)) := by
  apply closure_mono
  intro x hx hw
  apply hx
  change P.weight i x • a (⟨x,mem_univ _⟩ : (⊤ : Opens X.space)) = 0
  rw [hw,zero_smul]

theorem support_in_chart (a : SmoothForms X ⊤ p) (i : P.index) :
    closure (smoothFormSupport X p (cut X P p a i)) ⊆ (P.chart i).val.source :=
  (support_subset X P p a i).trans (P.subordinate i)

def compactCut (a : SmoothForms X ⊤ p) (i : P.index) : CompactSmoothForm X p :=
  ⟨cut X P p a i, (P.compact i).of_isClosed_subset isClosed_closure (support_subset X P p a i)⟩

def indices (a : CompactSmoothForm X p) : Finset P.index :=
  (P.locallyFinite.finite_nonempty_inter_compact a.property).toFinset

private theorem weight_sum (a : CompactSmoothForm X p) (x : X.space)
    (hx : x ∈ smoothFormSupport X p a.val) :
    ∑ i ∈ indices X P p a, P.weight i x = 1 := by
  apply HasSum.unique _ (P.sum_one x)
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  by_contra hw
  apply hi
  unfold indices
  rw [Set.Finite.mem_toFinset]
  exact ⟨x,subset_closure hw,subset_closure hx⟩

theorem sum_cuts (a : CompactSmoothForm X p) :
    (∑ i ∈ indices X P p a, cut X P p a.val i) = a.val := by
  apply ContMDiffSection.ext
  intro y
  let ev : SmoothForms X ⊤ p →+ _ := {
    toFun := fun f => f y
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  change ev (∑ i ∈ indices X P p a, cut X P p a.val i) = a.val y
  rw [map_sum]
  change (∑ i ∈ indices X P p a, P.weight i y.val • a.val y) = a.val y
  rw [← Finset.sum_smul]
  by_cases hy : y.val ∈ smoothFormSupport X p a.val
  · rw [weight_sum X P p a y.val hy,one_smul]
  · have hz : a.val y = 0 := not_not.mp hy
    rw [hz,smul_zero]

theorem derivative_sum_cuts (a : CompactSmoothForm X p) :
    (∑ i ∈ indices X P p a, smoothD X ⊤ p (cut X P p a.val i)) = smoothD X ⊤ p a.val := by
  rw [← map_sum,sum_cuts]

end CodexAIGC.CompactSmoothPartitionSplit

#print axioms CodexAIGC.CompactSmoothPartitionSplit.support_in_chart
#print axioms CodexAIGC.CompactSmoothPartitionSplit.derivative_sum_cuts
end CodexAIGCCompactSmoothPartitionSplitProof

section CodexAIGCManifoldCompactStokesProof
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ManifoldCompactStokes

open StokesCoordinateIntegral StokesCompactCoefficients StokesIntegralAdditivity

set_option maxHeartbeats 550000 in
theorem stokes (X : AnalyticManifold) (n : ℕ)
    (hn : n+1=2*X.dimension) (a : CompactSmoothForm X n) :
    integrateTop X (by simpa [hn] using smoothD X ⊤ n a.val) = 0 := by
  obtain ⟨P,b,hb⟩ := StokesSelectedPartition.exists_selected_partition X
  let s := CompactSmoothPartitionSplit.indices X P n a
  let aCut (i : P.index) := CompactSmoothPartitionSplit.compactCut X P n a.val i
  let dCut (i : P.index) := castCompact X hn (derivativeCompact X n (aCut i))
  have hsum : (∑ i ∈ s, dCut i).val = castForm X hn (smoothD X ⊤ n a.val) := by
    rw [Submodule.coe_sum]
    change (∑ i ∈ s, castForm X hn (smoothD X ⊤ n (aCut i).val)) =
      castForm X hn (smoothD X ⊤ n a.val)
    rw [← cast_sum]
    exact congrArg (castForm X hn) (CompactSmoothPartitionSplit.derivative_sum_cuts X P n a)
  have hzero (i : P.index) : compactIntegral X (dCut i) = 0 := by
    let c := StokesChartCoefficients.chart X (b i)
    have hCut : closure (smoothFormSupport X n (aCut i).val) ⊆ c.val.source := by
      change closure (smoothFormSupport X n (aCut i).val) ⊆
        (selectedAtlasChart X (b i).val).val.source
      rw [← hb i]
      exact CompactSmoothPartitionSplit.support_in_chart X P n a.val i
    have hdCut : closure (smoothFormSupport X (2 * X.dimension) (dCut i).val) ⊆ c.val.source := by
      change closure (smoothFormSupport X _ (castForm X hn (smoothD X ⊤ n (aCut i).val))) ⊆ _
      rw [cast_support X hn]
      exact (derivative_support X n (aCut i).val).trans hCut
    change integrateTop X (dCut i).val = 0
    rw [StokesIntegralLocalization.chart_integral X (dCut i) c hdCut]
    exact integral_derivative X n hn (aCut i) (b i) hCut
  change integrateTop X (castForm X hn (smoothD X ⊤ n a.val)) = 0
  rw [← hsum]
  change compactIntegral X (∑ i ∈ s, dCut i) = 0
  rw [map_sum]
  simp [hzero]

end CodexAIGC.ManifoldCompactStokes

#print axioms CodexAIGC.ManifoldCompactStokes.stokes
end CodexAIGCManifoldCompactStokesProof

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open TopologicalSpace

theorem integrateTop_stokes (X : AnalyticManifold) (n : ℕ)
    (hn : n+1=2*X.dimension) (a : CompactSmoothForm X n) :
    integrateTop X (by simpa [hn] using smoothD X ⊤ n a.val) = 0 := CodexAIGC.ManifoldCompactStokes.stokes X n hn a

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.integrateTop_stokes
