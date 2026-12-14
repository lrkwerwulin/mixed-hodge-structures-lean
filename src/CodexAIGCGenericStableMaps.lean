import CodexAIGCGenericCohomologyMaps
import CodexAIGCSpectralScalarNaturality
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge
section Transport
variable {K A B A' B' : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
theorem injective_right_of_equiv_square (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (f : A →ₗ[K] B) (g : A' →ₗ[K] B') (h : eB.toLinearMap.comp f=g.comp eA.toLinearMap)
    (hf : Function.Injective f) : Function.Injective g := by
  intro x y hxy
  have hx := congrArg (fun f => f (eA.symm x)) h
  have hy := congrArg (fun f => f (eA.symm y)) h
  change eB (f (eA.symm x))=g (eA (eA.symm x)) at hx
  change eB (f (eA.symm y))=g (eA (eA.symm y)) at hy
  rw [LinearEquiv.apply_symm_apply] at hx hy
  have he : f (eA.symm x)=f (eA.symm y) := eB.injective (hx.trans (hxy.trans hy.symm))
  exact eA.symm.injective (hf he)
end Transport
section PairCast
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
theorem subspacePairCast_gradedMap
    (P Q P₁ Q₁ : Submodule K V) (R S R₁ S₁ : Submodule K U)
    (hP : P=P₁) (hQ : Q=Q₁) (hR : R=R₁) (hS : S=S₁) (f : V →ₗ[K] U)
    (hPR : ∀ x, x ∈ P → f x ∈ R) (hQS : ∀ x, x ∈ Q → f x ∈ S)
    (hP₁R₁ : ∀ x, x ∈ P₁ → f x ∈ R₁) (hQ₁S₁ : ∀ x, x ∈ Q₁ → f x ∈ S₁) :
    (subspacePairCast R S R₁ S₁ hR hS).toLinearMap.comp (gradedMap P Q R S f hPR hQS)=
      (gradedMap P₁ Q₁ R₁ S₁ f hP₁R₁ hQ₁S₁).comp (subspacePairCast P Q P₁ Q₁ hP hQ).toLinearMap := by
  subst P₁
  subst Q₁
  subst R₁
  subst S₁
  rfl
end PairCast
namespace WeightedCochainComplex.Map
variable {K : Type v} [Field K] {C D : WeightedCochainComplex.{u} K}

theorem pageStabilityEquiv_natural (f : Map C D) (r : ℕ) (a n : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n) (hB : C.spectralBoundaries r a n=C.stableBoundaries a n)
    (hZ' : D.spectralCycles r a n=D.stableCycles a n) (hB' : D.spectralBoundaries r a n=D.stableBoundaries a n) :
    (D.pageStabilityEquiv r a n hZ' hB').toLinearMap.comp (f.spectralMap r a n)=
      (f.stablePageMap a n).comp (C.pageStabilityEquiv r a n hZ hB).toLinearMap :=
  subspacePairCast_gradedMap _ _ _ _ _ _ _ _ hZ hB hZ' hB' (f.chainMap.f n).hom
    (f.preserves_cycles r a n) (f.preserves_boundaries r a n)
    (f.preserves_stableCycles a n) (f.preserves_stableBoundaries a n)

theorem stablePageMap_injective_of_pages (f : Map C D)
    (h : ∀ r a n, Function.Injective (f.spectralMap r a n)) (a n : ℤ) :
    Function.Injective (f.stablePageMap a n) := by
  obtain ⟨R,hR⟩ := C.eventually_stable a n
  obtain ⟨S,hS⟩ := D.eventually_stable a n
  obtain ⟨hZ,hB⟩ := hR (max R S) (le_max_left _ _)
  obtain ⟨hZ',hB'⟩ := hS (max R S) (le_max_right _ _)
  exact injective_right_of_equiv_square (C.pageStabilityEquiv _ _ _ hZ hB)
    (D.pageStabilityEquiv _ _ _ hZ' hB') _ _ (f.pageStabilityEquiv_natural _ _ _ hZ hB hZ' hB') (h _ _ _)

theorem cohomologyLinear_injective_of_pages (f : Map C D)
    (h : ∀ r a n, Function.Injective (f.spectralMap r a n)) (n : ℤ) :
    Function.Injective (f.cohomologyLinear n) := by
  apply injective_of_filteredGradedMap_injective (C.cohomologyWeight n) (D.cohomologyWeight n)
    (f.cohomologyLinear n) (f.cohomologyLinear_preserves_weight n)
  intro a
  exact injective_right_of_equiv_square (C.stablePageGradedHomologyEquiv a n)
    (D.stablePageGradedHomologyEquiv a n) _ _ (f.stablePageGradedHomologyEquiv_natural a n)
      (f.stablePageMap_injective_of_pages h a n)

end WeightedCochainComplex.Map
end CodexAIGC.MixedHodge
