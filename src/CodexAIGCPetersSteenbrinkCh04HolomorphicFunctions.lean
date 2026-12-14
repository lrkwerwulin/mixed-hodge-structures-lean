import CodexAIGCPetersSteenbrinkCh04Sec03Statements
import Mathlib.Topology.Sheaves.LocalPredicate

/-! The actual holomorphic function ring is a subalgebra of functions on an
open set. It is identified with the earlier degree-zero holomorphic forms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

def zeroFormEvaluation (X : AnalyticManifold) (V : Opens X.space) :
    HolomorphicForm X V 0 →ₗ[ℂ] (V → ℂ) where
  toFun a x := zeroFormValue a (selectedAtlasChart X x.val)
    ((selectedAtlasChart X x.val).val x.val)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem zeroFormEvaluation_constant (X : AnalyticManifold) (V : Opens X.space) (c : ℂ) :
    zeroFormEvaluation X V (holomorphicConstantForm X V c) = fun _ => c := by
  funext x
  let e := selectedAtlasChart X x.val
  have hx : x.val ∈ e.val.source := (Classical.choose_spec (X.covers x.val)).2
  have hz : e.val x.val ∈ chartDomain X V e := by
    refine ⟨e.val.map_source hx, ?_⟩
    change e.val.symm (e.val x.val) ∈ interior (V : Set X.space)
    rw [e.val.left_inv hx, V.isOpen.interior_eq]
    exact x.property
  exact (Classical.choose_spec (exists_holomorphicConstantForm X V c)).1 e _ hz _

private def zeroFormProduct (X : AnalyticManifold) (V : Opens X.space)
    (a b : HolomorphicForm X V 0) : HolomorphicForm X V 0 := by
  let E := (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Coordinates X) ℂ (Fin 0)).toContinuousLinearEquiv
  refine ⟨fun e z => E (E.symm (a.val e z) * E.symm (b.val e z)), ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e z hz
    change E (E.symm (a.val e z) * E.symm (b.val e z)) = 0
    rw [a.property.1.1 e z hz, b.property.1.1 e z hz, map_zero, zero_mul, map_zero]
  · intro e f x hx he hf v
    change a.val e (e.val x) 0 * b.val e (e.val x) 0 =
      a.val f (f.val x) 0 * b.val f (f.val x) 0
    have ha := a.property.1.2 e f x hx he hf (0 : Fin 0 → Coordinates X)
    have hb := b.property.1.2 e f x hx he hf (0 : Fin 0 → Coordinates X)
    have hz : (fun i : Fin 0 => fderiv ℂ (fun z => f.val (e.val.symm z))
      (e.val x) ((0 : Fin 0 → Coordinates X) i)) = 0 := Subsingleton.elim _ _
    rw [hz] at ha hb
    exact congrArg₂ (fun u w : ℂ => u*w) ha hb
  · intro e z hz
    exact E.toContinuousLinearMap.analyticAt _ |>.comp
      (((E.symm.toContinuousLinearMap.analyticAt _).comp (a.property.2 e z hz)).mul
        ((E.symm.toContinuousLinearMap.analyticAt _).comp (b.property.2 e z hz)))

def holomorphicFunctionSubalgebra (X : AnalyticManifold) (V : Opens X.space) :
    Subalgebra ℂ (V → ℂ) where
  carrier := Set.range (zeroFormEvaluation X V)
  zero_mem' := ⟨0, map_zero (zeroFormEvaluation X V)⟩
  one_mem' := ⟨holomorphicConstantForm X V 1, zeroFormEvaluation_constant X V 1⟩
  add_mem' := by
    rintro f g ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a+b, map_add (zeroFormEvaluation X V) a b⟩
  mul_mem' := by
    rintro f g ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨zeroFormProduct X V a b, ?_⟩
    funext x
    let e := selectedAtlasChart X x.val
    let z := e.val x.val
    change a.val e z 0 * b.val e z 0 =
      a.val e z (fun i : Fin 0 => Fin.elim0 i) *
        b.val e z (fun i : Fin 0 => Fin.elim0 i)
    exact congrArg₂ (fun u w : ℂ => u*w)
      (congrArg (a.val e z) (Subsingleton.elim _ _))
      (congrArg (b.val e z) (Subsingleton.elim _ _))
  algebraMap_mem' := fun c =>
    ⟨holomorphicConstantForm X V c, zeroFormEvaluation_constant X V c⟩

abbrev HolomorphicFunction (X : AnalyticManifold) (V : Opens X.space) :=
  ↥(holomorphicFunctionSubalgebra X V)

def formZeroToFunction (X : AnalyticManifold) (V : Opens X.space) :
    HolomorphicForm X V 0 →ₗ[ℂ] HolomorphicFunction X V where
  toFun a := ⟨zeroFormEvaluation X V a, ⟨a,rfl⟩⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add (zeroFormEvaluation X V) a b
  map_smul' := by
    intro r a
    apply Subtype.ext
    exact map_smul (zeroFormEvaluation X V) r a

private theorem zeroFormEvaluation_coordinates (X : AnalyticManifold) (V : Opens X.space)
    (a : HolomorphicForm X V 0) (e : Chart X) (z : Coordinates X)
    (hz : z ∈ chartDomain X V e) :
    zeroFormValue a e z = zeroFormEvaluation X V a
      ⟨e.val.symm z, interior_subset hz.2⟩ := by
  let x : V := ⟨e.val.symm z, interior_subset hz.2⟩
  let f := selectedAtlasChart X x.val
  have hf : x.val ∈ f.val.source := (Classical.choose_spec (X.covers x.val)).2
  have h := a.property.1.2 e f x.val hz.2 (e.val.map_target hz.1) hf
    (fun i : Fin 0 => Fin.elim0 i)
  change a.val e (e.val (e.val.symm z)) _ = _ at h
  rw [e.val.right_inv hz.1] at h
  have hv : (fun i : Fin 0 => fderiv ℂ (fun w => f.val (e.val.symm w)) z (Fin.elim0 i)) =
      (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  rw [hv] at h
  exact h

theorem formZeroToFunction_bijective (X : AnalyticManifold) (V : Opens X.space) :
    Function.Bijective (formZeroToFunction X V) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have he : zeroFormEvaluation X V a = zeroFormEvaluation X V b :=
      congrArg Subtype.val hab
    apply Subtype.ext
    funext e z
    ext v
    by_cases hz : z ∈ chartDomain X V e
    · have hv : v = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
      rw [hv]
      exact (zeroFormEvaluation_coordinates X V a e z hz).trans
        ((congrFun he ⟨e.val.symm z, interior_subset hz.2⟩).trans
          (zeroFormEvaluation_coordinates X V b e z hz).symm)
    · rw [a.property.1.1 e z hz, b.property.1.1 e z hz]
  · rintro ⟨f, a, ha⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact ha

def holomorphicFunctionEquiv (X : AnalyticManifold) (V : Opens X.space) :
    HolomorphicForm X V 0 ≃ₗ[ℂ] HolomorphicFunction X V :=
  LinearEquiv.ofBijective (formZeroToFunction X V) (formZeroToFunction_bijective X V)

def functionRestrict (X : AnalyticManifold) {V W : Opens X.space} (h : W ≤ V) :
    HolomorphicFunction X V →ₐ[ℂ] HolomorphicFunction X W where
  toFun f := ⟨fun x => f.val ⟨x.val, h x.property⟩, by
    obtain ⟨a, ha⟩ := f.property
    refine ⟨formRestrict X h 0 a, ?_⟩
    funext x
    let e := selectedAtlasChart X x.val
    let z := e.val x.val
    have hx : x.val ∈ e.val.source := (Classical.choose_spec (X.covers x.val)).2
    have hz : z ∈ chartDomain X W e := by
      refine ⟨e.val.map_source hx, ?_⟩
      change e.val.symm (e.val x.val) ∈ interior (W : Set X.space)
      rw [e.val.left_inv hx, W.isOpen.interior_eq]
      exact x.property
    have hzV : z ∈ chartDomain X V e := ⟨hz.1, interior_mono h hz.2⟩
    change (if z ∈ chartDomain X W e then a.val e z else 0)
      (fun i : Fin 0 => Fin.elim0 i) = f.val ⟨x.val, h x.property⟩
    rw [if_pos hz]
    have he := zeroFormEvaluation_coordinates X V a e z hzV
    rw [ha] at he
    have hp : (⟨e.val.symm z, interior_subset hzV.2⟩ : V) =
        ⟨x.val, h x.property⟩ := Subtype.ext (e.val.left_inv hx)
    exact he.trans (congrArg f.val hp)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def chartFunctionValue (X : AnalyticManifold) (V : Opens X.space)
    (f : HolomorphicFunction X V) (e : Chart X) (z : Coordinates X) : ℂ :=
  if hz : z ∈ chartDomain X V e then f.val ⟨e.val.symm z, interior_subset hz.2⟩ else 0

private theorem chartFunctionValue_analytic (X : AnalyticManifold) (V : Opens X.space)
    (f : HolomorphicFunction X V) (e : Chart X) :
    AnalyticOnNhd ℂ (chartFunctionValue X V f e) (chartDomain X V e) := by
  obtain ⟨b, hb⟩ := f.property
  let E := (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Coordinates X) ℂ (Fin 0)).toContinuousLinearEquiv
  have han : AnalyticOnNhd ℂ (fun z => E.symm (b.val e z)) (chartDomain X V e) := by
    intro z hz
    exact E.symm.toContinuousLinearMap.analyticAt _ |>.comp (b.property.2 e z hz)
  apply AnalyticOnNhd.congr (e.val.isOpen_inter_preimage_symm isOpen_interior) han
  intro z hz
  change E.symm (b.val e z) = chartFunctionValue X V f e z
  have hz' : z ∈ chartDomain X V e := hz
  rw [chartFunctionValue, dif_pos hz']
  have he := zeroFormEvaluation_coordinates X V b e z hz
  have he' : b.val e z 0 = zeroFormEvaluation X V b ⟨e.val.symm z, interior_subset hz.2⟩ :=
    (congrArg (b.val e z) (Subsingleton.elim _ _)).trans he
  exact he'.trans (congrFun hb _)

private def plainChartFunction (X : AnalyticManifold) (V : Opens X.space)
    (f : V → ℂ) (e : Chart X) (z : Coordinates X) : ℂ :=
  if hz : z ∈ chartDomain X V e then f ⟨e.val.symm z, interior_subset hz.2⟩ else 0

private theorem plainChartFunction_at (X : AnalyticManifold) (V : Opens X.space)
    (f : V → ℂ) (e : Chart X) (x : V) (hx : x.val ∈ e.val.source) :
    plainChartFunction X V f e (e.val x.val) = f x := by
  have hz : e.val x.val ∈ chartDomain X V e := by
    refine ⟨e.val.map_source hx, ?_⟩
    change e.val.symm (e.val x.val) ∈ interior (V : Set X.space)
    rw [e.val.left_inv hx, V.isOpen.interior_eq]
    exact x.property
  rw [plainChartFunction, dif_pos hz]
  exact congrArg f (Subtype.ext (e.val.left_inv hx))

private theorem function_mem_of_chart_analytic (X : AnalyticManifold) (V : Opens X.space)
    (f : V → ℂ)
    (hf : ∀ e, AnalyticOnNhd ℂ (plainChartFunction X V f e) (chartDomain X V e)) :
    f ∈ holomorphicFunctionSubalgebra X V := by
  let E := (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Coordinates X) ℂ (Fin 0)).toContinuousLinearEquiv
  let a : HolomorphicForm X V 0 := ⟨fun e z => E (plainChartFunction X V f e z), by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e z hz
      change E (plainChartFunction X V f e z) = 0
      rw [plainChartFunction, dif_neg hz, map_zero]
    · intro e g x hx he hg v
      change E (plainChartFunction X V f e (e.val x)) v =
        E (plainChartFunction X V f g (g.val x)) _
      rw [plainChartFunction_at X V f e ⟨x, interior_subset hx⟩ he,
        plainChartFunction_at X V f g ⟨x, interior_subset hx⟩ hg]
      rfl
    · intro e z hz
      exact E.toContinuousLinearMap.analyticAt _ |>.comp (hf e z hz)⟩
  refine ⟨a, ?_⟩
  funext x
  let e := selectedAtlasChart X x.val
  have hx : x.val ∈ e.val.source := (Classical.choose_spec (X.covers x.val)).2
  change plainChartFunction X V f e (e.val x.val) = f x
  exact plainChartFunction_at X V f e x hx

private def holomorphicFunctionLocalPredicate (X : AnalyticManifold) :
    TopCat.LocalPredicate (fun _ : X.space => ℂ) where
  pred {V} f := f ∈ holomorphicFunctionSubalgebra X V
  res := by
    intro U V i f hf
    exact (functionRestrict X i.le ⟨f, hf⟩).property
  locality := by
    intro V f h
    apply function_mem_of_chart_analytic X V f
    intro e z hz
    let x : V := ⟨e.val.symm z, interior_subset hz.2⟩
    obtain ⟨O, hxO, i, hO⟩ := h x
    let g : HolomorphicFunction X O := ⟨fun y => f (i y), hO⟩
    have hzO : z ∈ chartDomain X O e := by
      refine ⟨hz.1, ?_⟩
      change e.val.symm z ∈ interior (O : Set X.space)
      rw [O.isOpen.interior_eq]
      exact hxO
    apply (chartFunctionValue_analytic X O g e z hzO).congr
    filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hzO] with w hw
    have hwO : w ∈ chartDomain X O e := hw
    have hwV : w ∈ chartDomain X V e := ⟨hwO.1, interior_mono i.le hwO.2⟩
    change chartFunctionValue X O g e w = plainChartFunction X V f e w
    rw [chartFunctionValue, dif_pos hwO, plainChartFunction, dif_pos hwV]
    rfl

def holomorphicRingPresheaf (X : AnalyticManifold) : TopCat.Presheaf CommRingCat X.space where
  obj V := CommRingCat.of (HolomorphicFunction X V.unop)
  map u := CommRingCat.ofHom (functionRestrict X (leOfHom u.unop)).toRingHom
  map_id := by
    intro V
    ext f x
    rfl
  map_comp := by
    intro U V W f g
    ext a x
    rfl

def holomorphicRingSheaf (X : AnalyticManifold) : TopCat.Sheaf CommRingCat X.space :=
  ⟨holomorphicRingPresheaf X, by
    apply (Presheaf.isSheaf_iff_isSheaf_forget (Opens.grothendieckTopology X.space)
      (holomorphicRingPresheaf X) (forget CommRingCat)).2
    exact TopCat.subpresheafToTypes.isSheaf (holomorphicFunctionLocalPredicate X)⟩

def holomorphicFunctionModulePresheaf (X : AnalyticManifold) :
    TopCat.Presheaf (ModuleCat ℂ) X.space where
  obj V := ModuleCat.of ℂ (HolomorphicFunction X V.unop)
  map u := ModuleCat.ofHom (functionRestrict X (leOfHom u.unop)).toLinearMap
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

def holomorphicFunctionModuleSheaf (X : AnalyticManifold) : ModuleSheaf ℂ X.space :=
  ⟨holomorphicFunctionModulePresheaf X, by
    apply (Presheaf.isSheaf_iff_isSheaf_forget (Opens.grothendieckTopology X.space)
      (holomorphicFunctionModulePresheaf X) (forget (ModuleCat ℂ))).2
    exact TopCat.subpresheafToTypes.isSheaf (holomorphicFunctionLocalPredicate X)⟩

private theorem formZeroToFunction_restrict (X : AnalyticManifold) {V W : Opens X.space}
    (h : W ≤ V) (a : HolomorphicForm X V 0) :
    formZeroToFunction X W (formRestrict X h 0 a) =
      functionRestrict X h (formZeroToFunction X V a) := by
  apply Subtype.ext
  funext x
  let e := selectedAtlasChart X x.val
  let z := e.val x.val
  have hx : x.val ∈ e.val.source := (Classical.choose_spec (X.covers x.val)).2
  have hz : z ∈ chartDomain X W e := by
    refine ⟨e.val.map_source hx, ?_⟩
    change e.val.symm (e.val x.val) ∈ interior (W : Set X.space)
    rw [e.val.left_inv hx, W.isOpen.interior_eq]
    exact x.property
  change (if z ∈ chartDomain X W e then a.val e z else 0)
    (fun i : Fin 0 => Fin.elim0 i) = a.val e z (fun i : Fin 0 => Fin.elim0 i)
  rw [if_pos hz]

/-- The bridge is fixed on the actual sheafification unit, not a new incompatible O_X. -/
theorem exists_holomorphicFunctionSheafIso (X : AnalyticManifold) :
    ∃! e : holomorphicFormSheaf X 0 ≅ holomorphicFunctionModuleSheaf X,
      ∀ (V : Opens X.space) (a : HolomorphicForm X V 0),
        (e.hom.hom.app (op V)).hom
          (((holomorphicSectionUnit X 0).app (op V)).hom a) =
            formZeroToFunction X V a := by
  let H : (Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ := holomorphicFormPresheaf X 0
  let A : ModuleSheaf ℂ X.space := holomorphicFunctionModuleSheaf X
  let β : H ≅ A.obj :=
    NatIso.ofComponents (fun V => (holomorphicFunctionEquiv X V.unop).toModuleIso) (by
      intro V W f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact formZeroToFunction_restrict X (leOfHom f.unop) a)
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let E := adj.homEquiv H A
  let e : holomorphicFormSheaf X 0 ≅ A :=
    (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).mapIso β ≪≫
      asIso (adj.counit.app A)
  have he : E e.hom = β.hom := by
    change E ((presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map β.hom ≫
      adj.counit.app A) = β.hom
    have hc : E.symm β.hom =
        (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map β.hom ≫
          adj.counit.app A := adj.homEquiv_counit H A β.hom
    exact (congrArg E hc).symm.trans (E.apply_symm_apply β.hom)
  refine ⟨e, ?_, ?_⟩
  · intro V a
    have h := he
    rw [Adjunction.homEquiv_unit] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) a
  · intro b hb
    apply Iso.ext
    apply E.injective
    rw [he]
    rw [Adjunction.homEquiv_unit]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact hb V.unop a

def holomorphicFunctionSheafIso (X : AnalyticManifold) :=
  Classical.choose (exists_holomorphicFunctionSheafIso X)

/-- Ordinary analytic differential, not the wild algebraic Kahler differential
of the abstract C-algebra of all holomorphic functions. -/
def holomorphicFunctionDerivative (X : AnalyticManifold) (V : Opens X.space) :
    HolomorphicFunction X V →ₗ[ℂ] HolomorphicForm X V 1 :=
  (formDerivative X V 0).comp (holomorphicFunctionEquiv X V).symm.toLinearMap

private def coefficientFormRaw (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)
    (f : HolomorphicFunction X V) (a : HolomorphicForm X V p) : RawForm X p :=
  fun e z => if hz : z ∈ chartDomain X V e then
    f.val ⟨e.val.symm z, interior_subset hz.2⟩ • a.val e z else 0

private theorem coefficientFormRaw_at (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)
    (f : HolomorphicFunction X V) (a : HolomorphicForm X V p) (e : Chart X)
    (x : V) (hx : x.val ∈ e.val.source) (v : Fin p → Coordinates X) :
    coefficientFormRaw X V p f a e (e.val x.val) v = f.val x * a.val e (e.val x.val) v := by
  have hz : e.val x.val ∈ chartDomain X V e := by
    refine ⟨e.val.map_source hx, ?_⟩
    change e.val.symm (e.val x.val) ∈ interior (V : Set X.space)
    rw [e.val.left_inv hx, V.isOpen.interior_eq]
    exact x.property
  rw [coefficientFormRaw, dif_pos hz]
  change f.val ⟨e.val.symm (e.val x.val), interior_subset hz.2⟩ * _ = _
  exact congrArg (fun y : V => f.val y * a.val e (e.val x.val) v)
    (Subtype.ext (e.val.left_inv hx))

def coefficientFormMultiply (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)
    (f : HolomorphicFunction X V) (a : HolomorphicForm X V p) : HolomorphicForm X V p :=
  ⟨fun e z => if hz : z ∈ chartDomain X V e then
    f.val ⟨e.val.symm z, interior_subset hz.2⟩ • a.val e z
    else 0, by
    change FormCompatible X V p (coefficientFormRaw X V p f a) ∧
      ∀ e, AnalyticOnNhd ℂ (coefficientFormRaw X V p f a e) (chartDomain X V e)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e z hz
      exact dif_neg hz
    · intro e g x hx he hg v
      rw [coefficientFormRaw_at X V p f a e ⟨x, interior_subset hx⟩ he v,
        coefficientFormRaw_at X V p f a g ⟨x, interior_subset hx⟩ hg]
      exact congrArg (fun u : ℂ => f.val ⟨x, interior_subset hx⟩ * u)
        (a.property.1.2 e g x hx he hg v)
    · intro e
      have han := (chartFunctionValue_analytic X V f e).smul (a.property.2 e)
      apply AnalyticOnNhd.congr (e.val.isOpen_inter_preimage_symm isOpen_interior) han
      intro z hz
      change chartFunctionValue X V f e z • a.val e z = coefficientFormRaw X V p f a e z
      have hz' : z ∈ chartDomain X V e := hz
      rw [chartFunctionValue, coefficientFormRaw, dif_pos hz']
      exact (show coefficientFormRaw X V p f a e z =
        f.val ⟨e.val.symm z, interior_subset hz'.2⟩ • a.val e z from dif_pos hz').symm⟩

instance holomorphicFormModuleFunctions (X : AnalyticManifold) (V : Opens X.space) (p : ℕ) :
    Module (HolomorphicFunction X V) (HolomorphicForm X V p) where
  smul := coefficientFormMultiply X V p
  one_smul := by
    intro a
    apply Subtype.ext
    funext e z
    change (coefficientFormMultiply X V p 1 a).val e z = a.val e z
    by_cases hz : z ∈ chartDomain X V e
    · simp only [coefficientFormMultiply, dif_pos hz]
      exact one_smul ℂ (a.val e z)
    · simp only [coefficientFormMultiply, dif_neg hz]
      exact (a.property.1.1 e z hz).symm
  mul_smul := by
    intro f g a
    apply Subtype.ext
    funext e z
    change (coefficientFormMultiply X V p (f*g) a).val e z =
      (coefficientFormMultiply X V p f (coefficientFormMultiply X V p g a)).val e z
    by_cases hz : z ∈ chartDomain X V e
    · simp only [coefficientFormMultiply, dif_pos hz]
      exact mul_smul (f.val ⟨e.val.symm z, interior_subset hz.2⟩)
        (g.val ⟨e.val.symm z, interior_subset hz.2⟩) (a.val e z)
    · simp only [coefficientFormMultiply, dif_neg hz]
  smul_zero := by
    intro f
    apply Subtype.ext
    funext e z
    change (coefficientFormMultiply X V p f 0).val e z = 0
    by_cases hz : z ∈ chartDomain X V e
    · simp only [coefficientFormMultiply, dif_pos hz]
      ext v
      exact (smul_zero (f.val ⟨e.val.symm z, interior_subset hz.2⟩) :
        f.val ⟨e.val.symm z, interior_subset hz.2⟩ • (0 : ℂ) = 0)
    · simp only [coefficientFormMultiply, dif_neg hz]
  smul_add := by
    intro f a b
    apply Subtype.ext
    funext e z
    change (coefficientFormMultiply X V p f (a+b)).val e z =
      (coefficientFormMultiply X V p f a).val e z +
        (coefficientFormMultiply X V p f b).val e z
    by_cases hz : z ∈ chartDomain X V e
    · simp only [coefficientFormMultiply, dif_pos hz]
      exact smul_add (f.val ⟨e.val.symm z, interior_subset hz.2⟩) (a.val e z) (b.val e z)
    · simp only [coefficientFormMultiply, dif_neg hz, add_zero]
  add_smul := by
    intro f g a
    apply Subtype.ext
    funext e z
    change (coefficientFormMultiply X V p (f+g) a).val e z =
      (coefficientFormMultiply X V p f a).val e z +
        (coefficientFormMultiply X V p g a).val e z
    by_cases hz : z ∈ chartDomain X V e
    · simp only [coefficientFormMultiply, dif_pos hz]
      exact add_smul (f.val ⟨e.val.symm z, interior_subset hz.2⟩)
        (g.val ⟨e.val.symm z, interior_subset hz.2⟩) (a.val e z)
    · simp only [coefficientFormMultiply, dif_neg hz, add_zero]
  zero_smul := by
    intro a
    apply Subtype.ext
    funext e z
    change (coefficientFormMultiply X V p 0 a).val e z = 0
    by_cases hz : z ∈ chartDomain X V e
    · simp only [coefficientFormMultiply, dif_pos hz]
      exact zero_smul ℂ (a.val e z)
    · simp only [coefficientFormMultiply, dif_neg hz]

def MeromorphicPoleCondition {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (f : HolomorphicFunction X (V ⊓ D.openComplement)) : Prop :=
  ∀ x : V, ∃ O : Opens X.space, ∃ hO : O ≤ V,
    x.val ∈ O ∧ ∃ c : AdaptedChart D.component x.val,
      (O : Set X.space) ⊆ c.chart.val.source ∧
      ∃ n : ℕ, ∃ g : HolomorphicFunction X O,
        ∀ (y : O) (hy : y.val ∈ D.openComplement),
          g.val y = (localEquation c (c.chart.val y.val))^n *
            f.val ⟨y.val, hO y.property, hy⟩

private theorem meromorphic_of_holomorphic {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (g : HolomorphicFunction X V) :
    MeromorphicPoleCondition D V (functionRestrict X inf_le_left g) := by
  intro x
  let c := Classical.choice (D.adapted x.val)
  let O : Opens X.space := V ⊓ ⟨c.chart.val.source, c.chart.val.open_source⟩
  refine ⟨O, inf_le_left, ⟨x.property, c.contains⟩, c,
    (fun y hy => hy.2), 0, functionRestrict X inf_le_left g, ?_⟩
  intro y hy
  simp only [pow_zero, one_mul]
  rfl

private def CodexAIGC_function_from_chart {X : AnalyticManifold} (O : Opens X.space)
    (e : Chart X) (hO : (O : Set X.space) ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : ∀ y ∈ O, AnalyticAt ℂ q (e.val y)) : HolomorphicFunction X O :=
  ⟨fun y => q (e.val y.val),function_mem_of_chart_analytic X O _ (by
    intro f z hz
    have hy : f.val.symm z ∈ O := interior_subset hz.2
    have ht := X.analytic_transition f.val f.property e.val e.property z ⟨hz.1,hO hy⟩
    have hc : AnalyticAt ℂ (fun w : Coordinates X => q (e.val (f.val.symm w))) z :=
      AnalyticAt.comp (g := q) (f := fun w : Coordinates X => e.val (f.val.symm w))
        (hq _ hy) ht
    apply hc.congr
    filter_upwards [(f.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
    have hw' : w ∈ chartDomain X O f := hw
    simp only [plainChartFunction,dif_pos hw'])⟩

private theorem CodexAIGC_meromorphic_common {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (a b : HolomorphicFunction X (V ⊓ D.openComplement))
    (ha : MeromorphicPoleCondition D V a) (hb : MeromorphicPoleCondition D V b) (x : V) :
    ∃ O : Opens X.space, ∃ hO : O ≤ V, x.val ∈ O ∧
      ∃ c : AdaptedChart D.component x.val, (O : Set X.space) ⊆ c.chart.val.source ∧
        ∃ n : ℕ, ∃ g h : HolomorphicFunction X O,
          (∀ (y : O) (hy : y.val ∈ D.openComplement),
            g.val y = (localEquation c (c.chart.val y.val))^n *
              a.val ⟨y.val,hO y.property,hy⟩) ∧
          (∀ (y : O) (hy : y.val ∈ D.openComplement),
            h.val y = (localEquation c (c.chart.val y.val))^n *
              b.val ⟨y.val,hO y.property,hy⟩) := by
  obtain ⟨A,hA,hxA,c,hC,n,g,hg⟩ := ha x
  obtain ⟨B,hB,hxB,d,hD,m,h,hh⟩ := hb x
  obtain ⟨q,hq,hqn,hqe⟩ := ChartEquationRatio.exists_ratio c.chart d.chart
    (fun j => Fin.castLE c.branches_le j) (fun j => Fin.castLE d.branches_le j)
    c.label d.label D.component x.val c.contains d.contains
    (fun j y hy => c.component_equation j y hy)
    (fun j y hy => d.component_equation j y hy)
  have hloc : ∀ᶠ y in nhds x.val, AnalyticAt ℂ q (c.chart.val y) ∧
      localEquation c (c.chart.val y) = q (c.chart.val y) * localEquation d (d.chart.val y) := by
    have hc := (c.chart.val.continuousAt c.contains).tendsto
    filter_upwards [c.chart.val.open_source.mem_nhds c.contains,
      hc.eventually (hq.eventually_analyticAt.and hqe)] with y hy he
    refine ⟨he.1,?_⟩
    simpa only [localEquation,c.chart.val.left_inv hy] using he.2
  obtain ⟨R,hR,hoR,hxR⟩ := eventually_nhds_iff.mp hloc
  let O : Opens X.space := (A ⊓ B) ⊓ ⟨R,hoR⟩
  have hO : O ≤ V := fun y hy => hA hy.1.1
  have hOC : (O : Set X.space) ⊆ c.chart.val.source := fun y hy => hC hy.1.1
  let C := CodexAIGC_function_from_chart O c.chart hOC (localEquation c) (by
    intro y hy
    unfold localEquation
    exact Finset.univ.analyticAt_fun_prod (fun j _ =>
      (ContinuousLinearMap.proj (Fin.castLE c.branches_le j) : Coordinates X →L[ℂ] ℂ).analyticAt _))
  let Q := CodexAIGC_function_from_chart O c.chart hOC q (by
    intro y hy
    exact (hR y hy.2).1)
  let G := functionRestrict X (show O ≤ A from fun _ hy => hy.1.1) g
  let H := functionRestrict X (show O ≤ B from fun _ hy => hy.1.2) h
  refine ⟨O,hO,⟨⟨hxA,hxB⟩,hxR⟩,c,hOC,n+m,G*C^m,(Q^m*H)*C^n,?_,?_⟩
  · intro y hy
    change g.val ⟨y.val,y.property.1.1⟩ * (localEquation c (c.chart.val y.val))^m =
      (localEquation c (c.chart.val y.val))^(n+m) * a.val ⟨y.val,hO y.property,hy⟩
    rw [hg ⟨y.val,y.property.1.1⟩ hy,pow_add]
    ring
  · intro y hy
    change (q (c.chart.val y.val)^m * h.val ⟨y.val,y.property.1.2⟩) *
      (localEquation c (c.chart.val y.val))^n =
      (localEquation c (c.chart.val y.val))^(n+m) * b.val ⟨y.val,hO y.property,hy⟩
    rw [hh ⟨y.val,y.property.1.2⟩ hy,pow_add]
    have hr := (hR y.val y.property.2).2
    rw [hr,mul_pow]
    ring

def meromorphicFunctionSubalgebra {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) :
    Subalgebra ℂ (HolomorphicFunction X (V ⊓ D.openComplement)) where
  carrier := {f | MeromorphicPoleCondition D V f}
  zero_mem' := by
    have h := meromorphic_of_holomorphic D V (0 : HolomorphicFunction X V)
    rw [map_zero] at h
    exact h
  one_mem' := by
    have h := meromorphic_of_holomorphic D V (1 : HolomorphicFunction X V)
    rw [map_one] at h
    exact h
  add_mem' := by
    intro a b ha hb x
    obtain ⟨O,hO,hx,c,hC,n,g,h,hg,hh⟩ := CodexAIGC_meromorphic_common D V a b ha hb x
    refine ⟨O,hO,hx,c,hC,n,g+h,?_⟩
    intro y hy
    change g.val y + h.val y =
      (localEquation c (c.chart.val y.val))^n *
        (a.val ⟨y.val,hO y.property,hy⟩ + b.val ⟨y.val,hO y.property,hy⟩)
    rw [hg y hy,hh y hy,mul_add]
  mul_mem' := by
    intro a b ha hb x
    obtain ⟨O,hO,hx,c,hC,n,g,h,hg,hh⟩ := CodexAIGC_meromorphic_common D V a b ha hb x
    refine ⟨O,hO,hx,c,hC,n+n,g*h,?_⟩
    intro y hy
    change g.val y * h.val y =
      (localEquation c (c.chart.val y.val))^(n+n) *
        (a.val ⟨y.val,hO y.property,hy⟩ * b.val ⟨y.val,hO y.property,hy⟩)
    rw [hg y hy,hh y hy,pow_add]
    ring
  algebraMap_mem' := by
    intro c
    have h := meromorphic_of_holomorphic D V (algebraMap ℂ (HolomorphicFunction X V) c)
    rw [AlgHom.commutes] at h
    exact h

abbrev MeromorphicFunction {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) := ↥(meromorphicFunctionSubalgebra D V)

def meromorphicRestrict {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {V W : Opens X.space} (h : W ≤ V) :
    MeromorphicFunction D V →ₐ[ℂ] MeromorphicFunction D W where
  toFun f := ⟨functionRestrict X (inf_le_inf_right _ h) f.val, by
    intro x
    obtain ⟨O, hO, hxO, c, hC, n, g, hg⟩ := f.property ⟨x.val, h x.property⟩
    refine ⟨O ⊓ W, inf_le_right, ⟨hxO, x.property⟩, c,
      (fun y hy => hC hy.1), n, functionRestrict X inf_le_left g, ?_⟩
    intro y hy
    exact hg ⟨y.val, y.property.1⟩ hy⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (functionRestrict X (inf_le_inf_right _ h))
  map_mul' := by
    intro a b
    apply Subtype.ext
    exact map_mul (functionRestrict X (inf_le_inf_right _ h)) a.val b.val
  map_zero' := by
    apply Subtype.ext
    exact map_zero (functionRestrict X (inf_le_inf_right _ h))
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add (functionRestrict X (inf_le_inf_right _ h)) a.val b.val
  commutes' := by
    intro c
    apply Subtype.ext
    exact (functionRestrict X (inf_le_inf_right _ h)).commutes c

def meromorphicRingPresheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    TopCat.Presheaf CommRingCat X.space where
  obj V := CommRingCat.of (MeromorphicFunction D V.unop)
  map u := CommRingCat.ofHom (meromorphicRestrict D (leOfHom u.unop)).toRingHom
  map_id := by
    intro V
    ext a x
    rfl
  map_comp := by
    intro U V W f g
    ext a x
    rfl

def meromorphicRingSheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    TopCat.Sheaf CommRingCat X.space := ⟨meromorphicRingPresheaf D, by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (meromorphicRingPresheaf D)).2
    intro ι U sf hs
    let W : ι → Opens X.space := fun i => U i ⊓ D.openComplement
    let sf' : ∀ i, HolomorphicFunction X (W i) := fun i => (sf i).val
    have hc : TopCat.Presheaf.IsCompatible (holomorphicRingPresheaf X) W sf' := by
      intro i j
      apply Subtype.ext
      funext y
      have hh := congrArg (fun a : MeromorphicFunction D (U i ⊓ U j) =>
        a.val.val ⟨y.val,⟨y.property.1.1,y.property.2.1⟩,y.property.1.2⟩) (hs i j)
      exact hh
    obtain ⟨g,hg,hgu⟩ := (holomorphicRingSheaf X).existsUnique_gluing W (by exact sf') (by exact hc)
    have hW : iSup W = (iSup U) ⊓ D.openComplement := by
      apply le_antisymm
      · apply iSup_le
        intro i y hy
        exact ⟨(le_iSup U i) hy.1,hy.2⟩
      · intro y hy
        obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy.1
        exact (le_iSup W i) ⟨hi,hy.2⟩
    let f : HolomorphicFunction X ((iSup U) ⊓ D.openComplement) :=
      functionRestrict X (le_of_eq hW.symm) g
    have hat (i : ι) (y : W i) :
        f.val ⟨y.val,⟨(le_iSup U i) y.property.1,y.property.2⟩⟩ = (sf i).val.val y := by
      have hh := congrArg (fun a : HolomorphicFunction X (W i) => a.val y) (hg i)
      exact hh
    have hf : MeromorphicPoleCondition D (iSup U) f := by
      intro x
      obtain ⟨i,hxi⟩ := Opens.mem_iSup.mp x.property
      obtain ⟨O,hO,hxO,c,hC,n,h,hh⟩ := (sf i).property ⟨x.val,hxi⟩
      refine ⟨O,hO.trans (le_iSup U i),hxO,c,hC,n,h,?_⟩
      intro y hy
      have he := hat i ⟨y.val,hO y.property,hy⟩
      exact (hh y hy).trans (congrArg
        (fun v : ℂ => (localEquation c (c.chart.val y.val))^n * v) he.symm)
    let gl : MeromorphicFunction D (iSup U) := ⟨f,hf⟩
    refine ⟨gl,?_,?_⟩
    · intro i
      apply Subtype.ext
      apply Subtype.ext
      funext y
      exact hat i y
    · intro t ht
      apply Subtype.ext
      apply Subtype.ext
      funext y
      obtain ⟨i,hyi⟩ := Opens.mem_iSup.mp y.property.1
      let yi : W i := ⟨y.val,hyi,y.property.2⟩
      have he := congrArg (fun a : MeromorphicFunction D (U i) => a.val.val yi) (ht i)
      exact he.trans (hat i yi).symm⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
