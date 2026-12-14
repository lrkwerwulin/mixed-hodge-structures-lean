import CodexAIGCPetersSteenbrinkCh04Foundations

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open TopologicalSpace
attribute [local instance] Classical.propDecidable
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace CodexAIGC.MixedHodge.ZeroFormAnalyticComposition

def compose (X : AnalyticManifold) (V : Set X.space) (a : HolomorphicForm X V 0)
    (g : ℂ → ℂ)
    (hg : ∀ e z, z ∈ chartDomain X V e → AnalyticAt ℂ g (a.val e z 0)) :
    HolomorphicForm X V 0 := by
  let E := (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Coordinates X) ℂ (Fin 0)).toContinuousLinearEquiv
  refine ⟨fun e z => if hz : z ∈ chartDomain X V e then E (g (a.val e z 0)) else 0, ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e z hz
    exact dif_neg hz
  · intro e f x hx he hf v
    have heV : e.val x ∈ chartDomain X V e :=
      ⟨e.val.map_source he, by simpa only [Set.mem_preimage, e.val.left_inv he] using hx⟩
    have hfV : f.val x ∈ chartDomain X V f :=
      ⟨f.val.map_source hf, by simpa only [Set.mem_preimage, f.val.left_inv hf] using hx⟩
    change (if hz : e.val x ∈ chartDomain X V e then E (g (a.val e (e.val x) 0)) else 0) v =
      (if hz : f.val x ∈ chartDomain X V f then E (g (a.val f (f.val x) 0)) else 0) _
    rw [dif_pos heV, dif_pos hfV]
    have h := a.property.1.2 e f x hx he hf (0 : Fin 0 → Coordinates X)
    have hz : (fun i : Fin 0 => fderiv ℂ (fun z => f.val (e.val.symm z))
      (e.val x) ((0 : Fin 0 → Coordinates X) i)) = 0 := Subsingleton.elim _ _
    rw [hz] at h
    exact congrArg g h
  · intro e
    have han : AnalyticOnNhd ℂ (fun z => E (g (a.val e z 0))) (chartDomain X V e) := by
      intro z hz
      have h : AnalyticAt ℂ (fun w => a.val e w 0) z := by
        change AnalyticAt ℂ (fun w => E.symm (a.val e w)) z
        exact (E.symm.toContinuousLinearMap.analyticAt _).comp (a.property.2 e z hz)
      exact (E.toContinuousLinearMap.analyticAt _).comp
        (f := fun w : Coordinates X => g (a.val e w 0)) (x := z)
        ((hg e z hz).comp (f := fun w : Coordinates X => a.val e w 0) (x := z) h)
    apply AnalyticOnNhd.congr (e.val.isOpen_inter_preimage_symm isOpen_interior) han
    intro z hz
    have hz' : z ∈ chartDomain X V e := hz
    have heq : (if hz : z ∈ chartDomain X V e then E (g (a.val e z 0)) else 0) =
      E (g (a.val e z 0)) := dif_pos hz'
    exact heq.symm

theorem compose_apply (X : AnalyticManifold) (V : Set X.space) (a : HolomorphicForm X V 0)
    (g : ℂ → ℂ) (hg : ∀ e z, z ∈ chartDomain X V e → AnalyticAt ℂ g (a.val e z 0))
    (e : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X V e)
    (v : Fin 0 → Coordinates X) : (compose X V a g hg).val e z v = g (a.val e z 0) := by
  change (if hz : z ∈ chartDomain X V e then
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Coordinates X) ℂ (Fin 0)) (g (a.val e z 0))
    else 0) v = _
  rw [dif_pos hz]
  rfl

end CodexAIGC.MixedHodge.ZeroFormAnalyticComposition
