import CodexAIGCGradedDetection

/-! Prepared and unverified: injectivity on every actual weight quotient
forces genuine strictness of a map between finite filtrations. No finite
dimension or Hodge structure is required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

theorem mem_step_of_filteredGradedMap_injective
    (W : IncreasingFiltration K V) (T : IncreasingFiltration K U)
    (f : V →ₗ[K] U) (h : ∀ n,(W.step n).map f ≤ T.step n)
    (hinj : ∀ n,Function.Injective (filteredGradedMap W T f h n))
    (a : ℤ) {x : V} (hx : f x ∈ T.step a) : x ∈ W.step a := by
  have hlower : ∀ n : ℤ,a ≤ n → ∀ y : V,
      y ∈ W.step n → f y ∈ T.step a → y ∈ W.step a := by
    intro n hn
    induction n,hn using Int.leInduction with
    | base => intro y hy _; exact hy
    | succ n hn ih =>
      intro y hy hfy
      have hz : gradedClass (W.step (n+1)) (W.step (n+1-1)) ⟨y,hy⟩ = 0 := by
        apply hinj (n+1)
        rw [map_zero]
        change gradedClass (T.step (n+1)) (T.step (n+1-1)) ⟨f y,_⟩ = 0
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        change f y ∈ T.step (n+1-1)
        exact T.monotone (by omega) hfy
      have hp := (Submodule.Quotient.mk_eq_zero _).mp hz
      change y ∈ W.step (n+1-1) at hp
      rw [show n+1-1=n by omega] at hp
      exact ih y hp hfy
  obtain ⟨L,N,hL,hN⟩ := W.bounded
  apply hlower (max a N) (le_max_left a N) x _ hx
  exact W.monotone (le_max_right a N) (by rw [hN]; trivial)

theorem strict_step_of_filteredGradedMap_injective
    (W : IncreasingFiltration K V) (T : IncreasingFiltration K U)
    (f : V →ₗ[K] U) (h : ∀ n,(W.step n).map f ≤ T.step n)
    (hinj : ∀ n,Function.Injective (filteredGradedMap W T f h n)) (a : ℤ) :
    (W.step a).map f = LinearMap.range f ⊓ T.step a := by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,h a ⟨x,hx,rfl⟩⟩
  · rintro y ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,mem_step_of_filteredGradedMap_injective W T f h hinj a hx,rfl⟩

end CodexAIGC.MixedHodge
