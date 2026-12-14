import CodexAIGCGradedDetection

/-! Prepared, unverified finite-filtration surjectivity detection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

theorem surjective_of_filteredGradedMap_surjective
    (W : IncreasingFiltration K V) (T : IncreasingFiltration K U)
    (f : V →ₗ[K] U) (h : ∀ n, (W.step n).map f ≤ T.step n)
    (hsurj : ∀ n, Function.Surjective (filteredGradedMap W T f h n)) :
    Function.Surjective f := by
  obtain ⟨L,Utop,hL,hU⟩ := T.bounded
  have hlift : ∀ n : ℤ, L ≤ n → ∀ y : U, y ∈ T.step n → ∃ x : V, f x=y := by
    intro n hn
    induction n,hn using Int.leInduction with
    | base =>
      intro y hy
      rw [hL] at hy
      exact ⟨0,by simpa only [map_zero] using hy.symm⟩
    | succ n hn ih =>
      intro y hy
      obtain ⟨z,hz⟩ := hsurj (n+1)
        (gradedClass (T.step (n+1)) (T.step (n+1-1)) ⟨y,hy⟩)
      obtain ⟨v,rfl⟩ := (W.gradedDenominator (n+1)).mkQ_surjective z
      have hc : gradedClass (T.step (n+1)) (T.step (n+1-1))
          ⟨f v.val,h (n+1) ⟨v.val,v.property,rfl⟩⟩ =
        gradedClass (T.step (n+1)) (T.step (n+1-1)) ⟨y,hy⟩ := hz
      have hp : y-f v.val ∈ T.step n := by
        have hz0 : gradedClass (T.step (n+1)) (T.step (n+1-1))
            (⟨y,hy⟩-⟨f v.val,h (n+1) ⟨v.val,v.property,rfl⟩⟩)=0 := by
          rw [map_sub,hc,sub_self]
        have hh := (Submodule.Quotient.mk_eq_zero _).mp hz0
        change y-f v.val ∈ T.step (n+1-1) at hh
        simpa only [show n+1-1=n by omega] using hh
      obtain ⟨w,hw⟩ := ih (y-f v.val) hp
      refine ⟨w+v.val,?_⟩
      rw [map_add,hw,sub_add_cancel]
  intro y
  exact hlift (max L Utop) (le_max_left L Utop) y
    (T.monotone (le_max_right L Utop) (by rw [hU]; trivial))
end CodexAIGC.MixedHodge
