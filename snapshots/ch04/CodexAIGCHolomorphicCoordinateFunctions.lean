import CodexAIGCPetersSteenbrinkCh04HolomorphicFunctions
import CodexAIGCHolomorphicLocalScalarProduct
import CodexAIGCAlternatingCoordinateAnalytic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace

namespace CodexAIGC.HolomorphicCoordinateFunctions
open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (e : Chart X) (V : Opens X.space)

theorem coordinate_mem (x : V) (hx : x.val ∈ e.val.source) : e.val x.val ∈ chartDomain X V e := by
  refine ⟨e.val.map_source hx, ?_⟩
  change e.val.symm (e.val x.val) ∈ interior (V : Set X.space)
  rw [e.val.left_inv hx, V.isOpen.interior_eq]
  exact x.property

def value (g : HolomorphicFunction X V) : Coordinates X → ℂ :=
  zeroFormValue ((holomorphicFunctionEquiv X V).symm g) e

theorem value_analytic (g : HolomorphicFunction X V) :
    AnalyticOnNhd ℂ (value e V g) (chartDomain X V e) := by
  intro z hz
  let a := (holomorphicFunctionEquiv X V).symm g
  let v : Fin 0 → Coordinates X := fun i => Fin.elim0 i
  change AnalyticAt ℂ (fun w => a.val e w v) z
  exact ((AlternatingCoordinateAnalytic.evaluation v).analyticAt _).comp (a.property.2 e z hz)

theorem value_at (g : HolomorphicFunction X V) (x : V) (hx : x.val ∈ e.val.source) :
    value e V g (e.val x.val) = g.val x := by
  let E := holomorphicFunctionEquiv X V
  let a := E.symm g
  let f := selectedAtlasChart X x.val
  have hf : x.val ∈ f.val.source := (Classical.choose_spec (X.covers x.val)).2
  have hx' : x.val ∈ interior (V : Set X.space) := V.isOpen.interior_eq.symm ▸ x.property
  have hb := a.property.1.2 e f x.val hx' hx hf (fun i : Fin 0 => Fin.elim0 i)
  have hv : (fun i : Fin 0 => fderiv ℂ (fun z => f.val (e.val.symm z)) (e.val x.val) (Fin.elim0 i)) =
      (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  rw [hv] at hb
  exact hb.trans (congrArg (fun c : HolomorphicFunction X V => c.val x) (E.apply_symm_apply g))

theorem value_from_coordinates (g : HolomorphicFunction X V) (z : Coordinates X)
    (hz : z ∈ chartDomain X V e) :
    value e V g z = g.val ⟨e.val.symm z, interior_subset hz.2⟩ := by
  let x : V := ⟨e.val.symm z, interior_subset hz.2⟩
  have h := value_at e V g x (e.val.map_target hz.1)
  change value e V g (e.val (e.val.symm z)) = _ at h
  simpa only [e.val.right_inv hz.1] using h

def fromCoordinates (hV : (V : Set X.space) ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : AnalyticOnNhd ℂ q (chartDomain X V e)) : HolomorphicFunction X V :=
  formZeroToFunction X V (HolomorphicLocalScalarProduct.form e hV q
    (fun x hx => hq _ (coordinate_mem e V ⟨x, interior_subset hx⟩ (hV (interior_subset hx))))
    (holomorphicConstantForm X V 1))

theorem fromCoordinates_at (hV : (V : Set X.space) ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : AnalyticOnNhd ℂ q (chartDomain X V e)) (x : V) :
    (fromCoordinates e V hV q hq).val x = q (e.val x.val) := by
  let f := selectedAtlasChart X x.val
  have hf : x.val ∈ f.val.source := (Classical.choose_spec (X.covers x.val)).2
  have hz := coordinate_mem f V x hf
  let a := holomorphicConstantForm X V 1
  let h : ∀ y ∈ interior (V : Set X.space), AnalyticAt ℂ q (e.val y) :=
    fun y hy => hq _ (coordinate_mem e V ⟨y, interior_subset hy⟩ (hV (interior_subset hy)))
  change (HolomorphicLocalScalarProduct.form e hV q h a).val f (f.val x.val)
    (fun i : Fin 0 => Fin.elim0 i) = q (e.val x.val)
  rw [HolomorphicLocalScalarProduct.formula e hV q h a f (f.val x.val) hz, f.val.left_inv hf]
  change q (e.val x.val) * a.val f (f.val x.val) (fun i : Fin 0 => Fin.elim0 i) = _
  have h1 : a.val f (f.val x.val) (fun i : Fin 0 => Fin.elim0 i) = 1 :=
    (Classical.choose_spec (exists_holomorphicConstantForm X V 1)).1 f _ hz _
  rw [h1, mul_one]

end CodexAIGC.HolomorphicCoordinateFunctions
