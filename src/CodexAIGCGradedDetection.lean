import CodexAIGCWeightedComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

def filteredGradedMap (W : IncreasingFiltration K V) (T : IncreasingFiltration K U)
    (f : V →ₗ[K] U) (h : ∀ n, (W.step n).map f ≤ T.step n) (n : ℤ) :
    W.Graded n →ₗ[K] T.Graded n :=
  gradedMap _ _ _ _ f (fun x hx => h n ⟨x,hx,rfl⟩) (fun x hx => h (n-1) ⟨x,hx,rfl⟩)

theorem injective_of_filteredGradedMap_injective
    (W : IncreasingFiltration K V) (T : IncreasingFiltration K U)
    (f : V →ₗ[K] U) (h : ∀ n, (W.step n).map f ≤ T.step n)
    (hinj : ∀ n, Function.Injective (filteredGradedMap W T f h n)) : Function.Injective f := by
  obtain ⟨a,b,ha,hb⟩ := W.bounded
  have hz : ∀ n : ℤ, a ≤ n → ∀ x : V, x ∈ W.step n → f x=0 → x=0 := by
    intro n hn
    induction n,hn using Int.leInduction with
    | base =>
      intro x hx hfx
      rw [ha] at hx
      exact hx
    | succ n hn ih =>
      intro x hx hfx
      let v : W.step (n+1) := ⟨x,hx⟩
      have hv0 : gradedClass (W.step (n+1)) (W.step (n+1-1)) v=0 := by
        apply hinj (n+1)
        rw [map_zero]
        change gradedClass (T.step (n+1)) (T.step (n+1-1)) ⟨f x,_⟩=0
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        change f x ∈ T.step (n+1-1)
        rw [hfx]
        exact Submodule.zero_mem _
      have hxprev := (Submodule.Quotient.mk_eq_zero _).mp hv0
      change x ∈ W.step (n+1-1) at hxprev
      rw [show n+1-1=n by omega] at hxprev
      exact ih x hxprev hfx
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  apply hz (max a b) (le_max_left a b) x
  · exact W.monotone (le_max_right a b) (by rw [hb]; trivial)
  · exact hx

end CodexAIGC.MixedHodge
