import CodexAIGCDifferentialStrictness
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
variable {K : Type v} [Field K] (C : WeightedCochainComplex.{u} K)

theorem spectralDifferential_eq_zero_of_strict
    (hstrict : ∀ n a : ℤ, ((C.weight n).step a).map (C.complex.d n (n+1)).hom=
      LinearMap.range (C.complex.d n (n+1)).hom ⊓ (C.weight (n+1)).step a)
    (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) : C.spectralDifferential r a n=0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r a n) (C.spectralBoundaries r a n)).mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change (C.complex.d n (n+1)).hom v.val ∈ C.spectralBoundaries r (a-(r:ℤ)) (n+1)
  have hd : (C.complex.d n (n+1)).hom v.val ∈
      ((C.weight n).step (a-(r:ℤ))).map (C.complex.d n (n+1)).hom := by
    rw [hstrict]
    exact ⟨⟨v.val,rfl⟩,v.property.2⟩
  obtain ⟨z,hz,hzv⟩ := hd
  apply Submodule.mem_sup_right
  change (C.complex.d n (n+1)).hom v.val ∈
    ((C.weight (n+1-1)).step (a-(r:ℤ)+(r:ℤ)-1)).map (C.complex.d (n+1-1) (n+1)).hom
  rw [show n+1-1=n by omega,show a-(r:ℤ)+(r:ℤ)-1=a-1 by omega]
  exact ⟨z,(C.weight n).monotone (by omega) hz,hzv⟩

end CodexAIGC.MixedHodge.WeightedCochainComplex
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

/-- The actual F spectral sequence uses the original coefficient field and F subspaces. -/
def filtrationSpectralComplex : WeightedCochainComplex.{u} K where
  complex := C.complex
  weight i := (C.filtration i).reverse
  weight_preserves i j a := C.filtration_preserves i j (-a)

/-- All-page W strictness derives actual E1 degeneration for the F spectral sequence. -/
theorem filtrationSpectralDifferential_eq_zero_of_all_pages
    (hstrict : ∀ r : ℕ, C.PageDifferentialStrict r)
    (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) :
    C.filtrationSpectralComplex.spectralDifferential r a n=0 := by
  apply C.filtrationSpectralComplex.spectralDifferential_eq_zero_of_strict
  · intro n a
    have h := C.incomingDifferential_filtration_strict_of_all_pages hstrict (n+1) (-a)
    rw [show n+1-1=n by omega] at h
    exact h
  · exact hr

end CodexAIGC.MixedHodge.BifilteredCochainComplex
