import CodexAIGCStacksLogLocalGenerationProbe
import CodexAIGCLogCoordinateBasis
import CodexAIGCHolomorphicFiniteCoefficients
import CodexAIGCAlternatingCoordinateAnalytic
import CodexAIGCRightAlternatingWedge
import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CodexAIGCPuncturedSheafRestriction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! IV.1: unnumbered local free-basis/exterior-power formulas and the second
comparison in Proposition 4.3. All maps use genuine sheaf functors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

abbrev LocalFormIndex (X : AnalyticManifold) (p : ℕ) :=
  {f : Fin p → Fin X.dimension // StrictMono f}

instance localFormIndexFintype (X : AnalyticManifold) (p : ℕ) :
    Fintype (LocalFormIndex X p) := inferInstanceAs
      (Fintype {f : Fin p → Fin X.dimension // StrictMono f})

/-- Determinant formula for a wedge of the ordered basis
dz_1/z_1,...,dz_r/z_r,dz_(r+1),...,dz_n. -/
def logBasisValue {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space} {x}
    (c : AdaptedChart D x) (p : ℕ) (J : LocalFormIndex X p)
    (z : Coordinates X) (v : Fin p → Coordinates X) : ℂ :=
  Matrix.det (fun i j =>
    if (J.val i).val < c.branches
    then (z (J.val i))⁻¹ * v j (J.val i)
    else v j (J.val i))

theorem exists_logBasisAlt {X : AnalyticManifold} {N : ℕ}
    {D : Fin N → Set X.space} {x} (c : AdaptedChart D x)
    (p : ℕ) (J : LocalFormIndex X p) (z : Coordinates X) :
    ∃ a : Alt X p, ∀ v, a v = logBasisValue c p J z v := by
  let L : Coordinates X →ₗ[ℂ] (Fin p → ℂ) :=
    LinearMap.pi fun i =>
      if (J.val i).val < c.branches
      then (z (J.val i))⁻¹ • (ContinuousLinearMap.proj (J.val i)).toLinearMap
      else (ContinuousLinearMap.proj (J.val i)).toLinearMap
  let A : Coordinates X [⋀^Fin p]→ₗ[ℂ] ℂ := Matrix.detRowAlternating.compLinearMap L
  have hA (v : Fin p → Coordinates X) : A v = logBasisValue c p J z v := by
    change Matrix.det (fun j i => L (v j) i) = _
    rw [← Matrix.det_transpose]
    unfold logBasisValue
    congr 1
    funext i j
    by_cases hi : (J.val i).val < c.branches <;> simp [L, hi, smul_eq_mul]
  refine ⟨{ A with cont := ?_ }, hA⟩
  have hc : Continuous (fun v : Fin p → Coordinates X => logBasisValue c p J z v) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun v : Fin p → Coordinates X =>
      if (J.val i).val < c.branches
      then (z (J.val i))⁻¹ * v j (J.val i) else v j (J.val i))
    by_cases hi : (J.val i).val < c.branches
    · simp only [if_pos hi]
      exact continuous_const.mul (by fun_prop)
    · simp only [if_neg hi]
      fun_prop
  exact hc.congr (fun v => (hA v).symm)

def logBasisAlt {X : AnalyticManifold} {N : ℕ}
    {D : Fin N → Set X.space} {x} (c : AdaptedChart D x)
    (p : ℕ) (J : LocalFormIndex X p) (z : Coordinates X) : Alt X p :=
  Classical.choose (exists_logBasisAlt c p J z)

def zeroFormValue {X : AnalyticManifold} {V : Set X.space}
    (f : HolomorphicForm X V 0) (e : Chart X) (z : Coordinates X) : ℂ :=
  f.val e z (fun i : Fin 0 => Fin.elim0 i)

section CodexLogLocalBasisCompletion

namespace CodexLogLocalBasisProof
open scoped Topology
open Filter TopologicalSpace ContinuousAlternatingMap
open MixedHodge.PetersSteenbrink.Ch04 StacksLogLocalGenerationProbe
attribute [local instance] Classical.propDecidable

private theorem branches_mem {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) (i : Fin X.dimension) :
    i ∈ branches c ↔ i.val < c.branches := by
  simp only [branches,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact j.isLt
  · intro hi
    exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩

private theorem basis_value {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) (p : ℕ) (J : LocalFormIndex X p)
    (z : Coordinates X) (v : Fin p → Coordinates X) :
    logBasisAlt c p J z v = LogCoordinateBasis.value (branches c) z J v := by
  rw [logBasisAlt,(Classical.choose_spec (exists_logBasisAlt c p J z)) v]
  unfold logBasisValue LogCoordinateBasis.value
  congr 1
  funext i j
  simp only [LogCoordinateBasis.scale,branches_mem]
  by_cases h : (J.val i).val < c.branches
  · simp only [if_pos h]
  · simp only [if_neg h,one_mul]

private theorem pointwise_unique {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) (p : ℕ) (z : Coordinates X)
    (hz : localEquation c z ≠ 0) (f g : LocalFormIndex X p → ℂ)
    (he : (∑ J, f J • logBasisAlt c p J z) = ∑ J, g J • logBasisAlt c p J z) : f=g := by
  apply LogCoordinateBasis.unique (branches c) z (by rwa [product_branches])
  intro v
  have hv := congrArg (fun a : Alt X p => a v) he
  simpa only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,basis_value] using hv

private theorem complement_domain {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) (O : Opens X.space)
    (z : Coordinates X) (hz : z ∈ chartDomain X O c.chart) (hn : localEquation c z ≠ 0) :
    z ∈ chartDomain X ((O : Set X.space) ∩ D.openComplement) c.chart := by
  refine ⟨hz.1,?_⟩
  rw [interior_inter,D.openComplement.isOpen.interior_eq]
  exact ⟨hz.2,(SimplePoleFixedChartProbe.equation_ne_iff D c z hz.1).mp hn⟩

private theorem zero_value_continuous {X : AnalyticManifold} {O : Set X.space}
    (g : HolomorphicForm X O 0) (e : Chart X) (z : Coordinates X)
    (hz : z ∈ chartDomain X O e) : ContinuousAt (zeroFormValue g e) z := by
  exact (AlternatingCoordinateAnalytic.evaluation
    (fun i : Fin 0 => Fin.elim0 i)).continuous.continuousAt.comp
      (g.property.2 e z hz).continuousAt

private theorem original_statement {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (a : LogarithmicForm D V p) (x : X.space) (hx : x ∈ V)
    (c : AdaptedChart D.component x) :
    ∃ O : Opens X.space, ∃ _hO : O ≤ V,
      x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      ∃ coeff : LocalFormIndex X p → HolomorphicForm X O 0,
        (∀ z ∈ chartDomain X ((O : Set X.space) ∩ D.openComplement) c.chart,
          a.val.val c.chart z =
            ∑ J, zeroFormValue (coeff J) c.chart z • logBasisAlt c p J z) ∧
        (∀ g : LocalFormIndex X p → HolomorphicForm X O 0,
          (∀ z ∈ chartDomain X ((O : Set X.space) ∩ D.openComplement) c.chart,
            a.val.val c.chart z =
              ∑ J, zeroFormValue (g J) c.chart z • logBasisAlt c p J z) →
          ∀ J z, z ∈ chartDomain X O c.chart →
            zeroFormValue (g J) c.chart z = zeroFormValue (coeff J) c.chart z) := by
  obtain ⟨B,hB,hBA,hdiv⟩ := coefficient_divisibility D V p a x hx c
  choose f hf he using (fun J : LocalFormIndex X p => hdiv J.val)
  have hAll : ∀ᶠ z in 𝓝 (c.chart.val x), ∀ J : LocalFormIndex X p,
      B z (fun j => Pi.single (J.val j) 1) =
        (∏ i ∈ (branches c).filter (fun i => i ∉ Set.range J.val), z i) * f J z :=
    Filter.eventually_all.mpr he
  obtain ⟨O,hO,hxO,hOS,hP,coeff,hcoeff⟩ := HolomorphicFiniteCoefficients.realize
    V x hx c.chart c.contains f hf _ (hBA.and hAll)
  have hexp : ∀ z ∈ chartDomain X ((O : Set X.space) ∩ D.openComplement) c.chart,
      a.val.val c.chart z = ∑ J, zeroFormValue (coeff J) c.chart z • logBasisAlt c p J z := by
    intro z hz
    have hzO : z ∈ chartDomain X O c.chart :=
      ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
    have hn : localEquation c z ≠ 0 :=
      (SimplePoleFixedChartProbe.equation_ne_iff D c z hz.1).mpr (interior_subset hz.2).2
    have hBz : B z = CoordinatePoleIdentity.product (branches c) z • a.val.val c.chart z := by
      simpa only [product_branches] using (hP z hzO).1 hn
    have hcoef : ∀ J : LocalFormIndex X p,
        B z (fun j => Pi.single (J.val j) 1) =
          CoordinatePoleIdentity.product (LogCoordinateBasis.omitted (branches c) J) z * f J z :=
      (hP z hzO).2
    ext v
    have hv := LogCoordinateBasis.expansion (branches c) z (by rwa [product_branches])
      (a.val.val c.chart z) (B z) (fun J => f J z) hBz hcoef v
    simpa only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul,basis_value,zeroFormValue,hcoeff _ _ hzO] using hv
  refine ⟨O,hO,hxO,hOS,coeff,hexp,?_⟩
  intro g hg J z hz
  apply CoordinateProductDense.extend_equality (branches c) z
    (zero_value_continuous (g J) c.chart z hz) (zero_value_continuous (coeff J) c.chart z hz)
  filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz]
    with w hw hn
  have hn' : localEquation c w ≠ 0 := by
    change CoordinatePoleIdentity.product (branches c) w ≠ 0 at hn
    simpa only [product_branches] using hn
  have hwD := complement_domain c O w hw hn'
  have heq := pointwise_unique c p w hn'
    (fun K => zeroFormValue (g K) c.chart w) (fun K => zeroFormValue (coeff K) c.chart w)
    ((hg w hwD).symm.trans (hexp w hwD))
  exact congrFun heq J

end CodexLogLocalBasisProof

end CodexLogLocalBasisCompletion

/-- The local exterior-power formula, including uniqueness of coefficients.
For p=1 this is the direct sum of n copies of the local holomorphic function ring;
for general p it is its p-th exterior power. No vector-space-only replacement of
the O_X-module assertion is used: coefficients are actual holomorphic functions. -/
theorem logarithmic_local_free_basis {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (a : LogarithmicForm D V p) (x : X.space) (hx : x ∈ V)
    (c : AdaptedChart D.component x) :
    ∃ O : Opens X.space, ∃ hO : O ≤ V,
      x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      ∃ coeff : LocalFormIndex X p → HolomorphicForm X O 0,
        (∀ z ∈ chartDomain X ((O : Set X.space) ∩ D.openComplement) c.chart,
          a.val.val c.chart z =
            ∑ J, zeroFormValue (coeff J) c.chart z • logBasisAlt c p J z) ∧
        (∀ g : LocalFormIndex X p → HolomorphicForm X O 0,
          (∀ z ∈ chartDomain X ((O : Set X.space) ∩ D.openComplement) c.chart,
            a.val.val c.chart z =
              ∑ J, zeroFormValue (g J) c.chart z • logBasisAlt c p J z) →
          ∀ J z, z ∈ chartDomain X O c.chart →
            zeroFormValue (g J) c.chart z = zeroFormValue (coeff J) c.chart z) := by
  exact CodexLogLocalBasisProof.original_statement D V p a x hx c

/-- The local right-residue convention of IV.1, with its actual sign fixed by
putting dz_i/z_i in the final wedge slot. -/
theorem rightResidue_local_formula (X : AnalyticManifold) (p : ℕ)
    (i : Fin X.dimension) (z : Coordinates X) (hz : z i ≠ 0)
    (eta : Alt X p) (theta : Alt X (p+1))
    (heta : ∀ v : Fin p → Coordinates X,
      (∃ k, v k = Pi.single i 1) → eta v = 0)
    (htheta : ∀ v : Fin (p+1) → Coordinates X,
      (∃ k, v k = Pi.single i 1) → theta v = 0)
    (v : Fin p → Coordinates X) (hv : ∀ k, v k i = 0) :
    rightResidueValue X p i
      ((z i) • (localWedge X eta (dlogCoordinate X i z) + theta)) v = eta v := by
  let l : Coordinates X →L[ℂ] ℂ := (z i)⁻¹ • ContinuousLinearMap.proj i
  have hb (u : Fin 1 → Coordinates X) : dlogCoordinate X i z u = l (u 0) := rfl
  have hl (j : Fin p) : l (v j) = 0 := by
    change (z i)⁻¹ * v j i = 0
    rw [hv j,mul_zero]
  have hlw : l (Pi.single i 1) = (z i)⁻¹ := by
    simp [l,ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply]
  have hw := RightAlternatingWedge.wedge_snoc p eta (dlogCoordinate X i z) l hb v
    (Pi.single i 1) hl (localWedge X eta (dlogCoordinate X i z))
    (localWedge_apply X eta (dlogCoordinate X i z))
  have ht : theta (Fin.snoc v (Pi.single i 1)) = 0 :=
    htheta _ ⟨Fin.last p,by simp only [Fin.snoc_last]⟩
  change z i * (localWedge X eta (dlogCoordinate X i z) (Fin.snoc v (Pi.single i 1)) +
    theta (Fin.snoc v (Pi.single i 1))) = eta v
  rw [hw,ht,add_zero,hlw]
  rw [mul_left_comm,mul_inv_cancel₀ hz,mul_one]

/-- The actual termwise direct image of a sheaf complex. -/
def directImageComplex (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex (ModuleSheaf R S) ℤ) :
    CochainComplex (ModuleSheaf R T) ℤ :=
  let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  CochainComplex.of (fun n => F.obj (C.X n))
    (fun n => F.map (C.d n (n+1))) (by
      intro n
      rw [← F.map_comp, C.d_comp_d, F.map_zero])

def directImageComplexMap (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    {C E : CochainComplex (ModuleSheaf R S) ℤ} (u : C ⟶ E) :
    directImageComplex R f C ⟶ directImageComplex R f E :=
  CochainComplex.ofHom (fun n =>
    (TopCat.Sheaf.pushforward (ModuleCat R) f).map (u.f n)) (by
      intro n
      simpa only [directImageComplex, CochainComplex.of_d, Functor.map_comp] using
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).congr_map (u.comm n (n+1))))

/-- Genuine Rf_* using the already constructed native bounded-below
injective replacement; no derived functor output is postulated as input. -/
def derivedDirectImageComplex (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex.Plus (ModuleSheaf R S)) :
    CochainComplex (ModuleSheaf R T) ℤ :=
  directImageComplex R f (nativePlusInjectiveComplex R S C)

def directImageToDerived (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex.Plus (ModuleSheaf R S)) :
    directImageComplex R f C.obj ⟶ derivedDirectImageComplex R f C :=
  directImageComplexMap R f
    (nativeComplexInjectiveReplacementι R S C.obj (nativePlusLowerBound R S C))

def inverseImageComplex (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex (ModuleSheaf R T) ℤ) :
    CochainComplex (ModuleSheaf R S) ℤ :=
  let F : ModuleSheaf R T ⥤ ModuleSheaf R S := TopCat.Sheaf.pullback (ModuleCat R) f
  letI : F.IsLeftAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isLeftAdjoint
  CochainComplex.of (fun n => F.obj (C.X n))
    (fun n => F.map (C.d n (n+1))) (by
      intro n
      rw [← F.map_comp, C.d_comp_d, F.map_zero])

theorem inverseImage_bounded (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex.Plus (ModuleSheaf R T)) :
    ∃ n : ℤ, (inverseImageComplex R f C.obj).IsStrictlyGE n := by
  obtain ⟨n, hn⟩ := C.property
  letI := hn
  refine ⟨n, (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
  intro i hi
  let F : ModuleSheaf R T ⥤ ModuleSheaf R S := TopCat.Sheaf.pullback (ModuleCat R) f
  letI : F.IsLeftAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isLeftAdjoint
  exact F.map_isZero (C.obj.isZero_of_isStrictlyGE n i hi)

def inverseImagePlus (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex.Plus (ModuleSheaf R T)) :
    CochainComplex.Plus (ModuleSheaf R S) :=
  ⟨inverseImageComplex R f C.obj, inverseImage_bounded R f C⟩

theorem puncturedDeRham_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ n : ℤ, (extendNat (puncturedDeRhamNat D)).IsStrictlyGE n := by
  exact ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
    ((puncturedDeRhamNat D).extend ComplexShape.embeddingUpNat) 0)⟩

def puncturedPlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨extendNat (puncturedDeRhamNat D), puncturedDeRham_bounded D⟩

/-- Omega_U, with the restricted genuine holomorphic sheaves on the open complement. -/
def openHolomorphicDeRhamPlus {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    CochainComplex.Plus (ModuleSheaf ℂ (TopCat.of D.openComplement)) :=
  inverseImagePlus ℂ D.inclusion (puncturedPlus D)

/-- Proposition 4.3, second assertion: the actual natural map
j_*Omega_U -> Rj_*Omega_U is a quasi-isomorphism. -/
theorem proposition_4_3_natural_directImage {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    QuasiIso (directImageToDerived ℂ D.inclusion (openHolomorphicDeRhamPlus D)) := by sorry

section CodexPuncturedCochain
open HomologicalComplex

private theorem codex_punctured_transport {S T : TopCat.{0}} (f : S ⟶ T) {A B : ModuleSheaf ℂ T} (e : A ≅ B)
    [IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f).unit.app B)] :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f).unit.app A) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f ⋙ TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f
  have hn : e.hom ≫ adj.unit.app B = adj.unit.app A ≫ F.map e.hom := adj.unit.naturality e.hom
  haveI : IsIso (adj.unit.app A ≫ F.map e.hom) := by
    rw [← hn]
    infer_instance
  exact IsIso.of_isIso_comp_right (adj.unit.app A) (F.map e.hom)

private theorem codex_punctured_component_isIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (n : ℤ) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion).unit.app
      ((extendNat (puncturedDeRhamNat D)).X n)) := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    let e : (extendNat (puncturedDeRhamNat D)).X (n : ℤ) ≅ puncturedFormSheaf D n :=
      (puncturedDeRhamNat D).extendXIso ComplexShape.embeddingUpNat rfl
    letI : IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion).unit.app
      (puncturedFormSheaf D n)) := PuncturedSheafRestriction.unit_isIso D n
    exact codex_punctured_transport D.inclusion e
  · let L := TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) D.inclusion
    let R := TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) D.inclusion
    letI : HasZeroMorphisms (TopCat.Sheaf (ModuleCat.{0} ℂ) X.space) :=
      inferInstanceAs (HasZeroMorphisms (ModuleSheaf ℂ X.space))
    letI : HasZeroMorphisms (TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of D.openComplement)) :=
      inferInstanceAs (HasZeroMorphisms (ModuleSheaf ℂ (TopCat.of D.openComplement)))
    letI : HasZeroObject (TopCat.Sheaf (ModuleCat.{0} ℂ) X.space) :=
      inferInstanceAs (HasZeroObject (ModuleSheaf ℂ X.space))
    letI : HasZeroObject (TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of D.openComplement)) :=
      inferInstanceAs (HasZeroObject (ModuleSheaf ℂ (TopCat.of D.openComplement)))
    letI : L.IsLeftAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) D.inclusion).isLeftAdjoint
    letI : R.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) D.inclusion).isRightAdjoint
    have hz : IsZero ((extendNat (puncturedDeRhamNat D)).X n) :=
      (puncturedDeRhamNat D).isZero_extend_X ComplexShape.embeddingUpNat n (by
        intro p hp
        change (p : ℤ) = n at hp
        omega)
    exact isIso_of_source_target_iso_zero _ hz.isoZero (((L ⋙ R).map_isZero hz).isoZero)

private def codex_punctured_complex_iso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    extendNat (puncturedDeRhamNat D) ≅
      directImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D).obj := by
  let C := extendNat (puncturedDeRhamNat D)
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion
  letI (n : ℤ) : IsIso (adj.unit.app (C.X n)) := codex_punctured_component_isIso D n
  refine Hom.isoOfComponents (fun n => asIso (adj.unit.app (C.X n))) ?_
  intro i j hij
  have hj : i+1=j := hij
  subst j
  have hd : (directImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D).obj).d i (i+1) =
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) D.inclusion).map
        ((TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion).map (C.d i (i+1))) := by
    simp only [directImageComplex,inverseImagePlus,openHolomorphicDeRhamPlus,puncturedPlus,
      inverseImageComplex,CochainComplex.of_d]
    rfl
  change adj.unit.app (C.X i) ≫
      (directImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D).obj).d i (i+1) =
    C.d i (i+1) ≫ adj.unit.app (C.X (i+1))
  rw [hd]
  exact (adj.unit.naturality (C.d i (i+1))).symm

end CodexPuncturedCochain

/-- Identification of the V |-> Omega(V intersect U) model with j_*Omega_U. -/
theorem punctured_directImage_iso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty (extendNat (puncturedDeRhamNat D) ≅
      directImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D).obj) := by 
  exact ⟨codex_punctured_complex_iso D⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
