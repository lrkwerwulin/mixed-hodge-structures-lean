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

theorem integrateTop_independent (X : AnalyticManifold) (P Q : IntegrationPartition X)
    (a : CompactSmoothForm X (2*X.dimension)) :
    integrateTopWith X P a.val = integrateTopWith X Q a.val := by sorry

theorem integrateTop_stokes (X : AnalyticManifold) (n : ℕ)
    (hn : n+1=2*X.dimension) (a : CompactSmoothForm X n) :
    integrateTop X (by simpa [hn] using smoothD X ⊤ n a.val) = 0 := by sorry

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
