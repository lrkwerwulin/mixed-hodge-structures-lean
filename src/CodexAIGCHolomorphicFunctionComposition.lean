import CodexAIGCPetersSteenbrinkCh04HolomorphicFunctions
import CodexAIGCZeroFormAnalyticComposition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace CodexAIGC.MixedHodge.HolomorphicFunctionComposition

theorem value_in_chart (X : AnalyticManifold) (V : Opens X.space)
    (f : HolomorphicFunction X V) (a : HolomorphicForm X V 0)
    (ha : zeroFormEvaluation X V a = f.val) (e : Chart X) (z : Coordinates X)
    (hz : z ∈ chartDomain X V e) :
    a.val e z 0 = f.val ⟨e.val.symm z, interior_subset hz.2⟩ := by
  let x : V := ⟨e.val.symm z, interior_subset hz.2⟩
  let d := selectedAtlasChart X x.val
  have hd : x.val ∈ d.val.source := (Classical.choose_spec (X.covers x.val)).2
  have h := a.property.1.2 e d x.val hz.2 (e.val.map_target hz.1) hd
    (0 : Fin 0 → Coordinates X)
  change a.val e (e.val (e.val.symm z)) _ = _ at h
  rw [e.val.right_inv hz.1] at h
  have hv : (fun i : Fin 0 => fderiv ℂ (fun w => d.val (e.val.symm w)) z
    ((0 : Fin 0 → Coordinates X) i)) = 0 := Subsingleton.elim _ _
  rw [hv] at h
  have ha0 := congrFun ha x
  change a.val d (d.val x.val) (fun i : Fin 0 => Fin.elim0 i) = f.val x at ha0
  exact h.trans ((congrArg (a.val d (d.val x.val)) (Subsingleton.elim _ _)).trans ha0)

def map (X : AnalyticManifold) (V : Opens X.space) (f : HolomorphicFunction X V)
    (g : ℂ → ℂ) (hg : ∀ x : V, AnalyticAt ℂ g (f.val x)) :
    HolomorphicFunction X V :=
  ⟨fun x => g (f.val x), by
    obtain ⟨a, ha⟩ := f.property
    have hg' : ∀ e z, z ∈ chartDomain X V e → AnalyticAt ℂ g (a.val e z 0) := by
      intro e z hz
      rw [value_in_chart X V f a ha e z hz]
      exact hg ⟨e.val.symm z, interior_subset hz.2⟩
    refine ⟨ZeroFormAnalyticComposition.compose X V a g hg', ?_⟩
    funext x
    let e := selectedAtlasChart X x.val
    let z := e.val x.val
    have hx : x.val ∈ e.val.source := (Classical.choose_spec (X.covers x.val)).2
    have hz : z ∈ chartDomain X V e := by
      refine ⟨e.val.map_source hx, ?_⟩
      change e.val.symm (e.val x.val) ∈ interior (V : Set X.space)
      rw [e.val.left_inv hx, V.isOpen.interior_eq]
      exact x.property
    change (ZeroFormAnalyticComposition.compose X V a g hg').val e z
      (fun i : Fin 0 => Fin.elim0 i) = g (f.val x)
    rw [ZeroFormAnalyticComposition.compose_apply X V a g hg' e z hz]
    have hp : (⟨e.val.symm z, interior_subset hz.2⟩ : V) = x := Subtype.ext (e.val.left_inv hx)
    exact congrArg g ((value_in_chart X V f a ha e z hz).trans (congrArg f.val hp))⟩

end CodexAIGC.MixedHodge.HolomorphicFunctionComposition
