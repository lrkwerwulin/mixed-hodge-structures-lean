import CodexAIGCBoundedWeightedRestriction
import CodexAIGCGenericSpectralMaps

/-! Prepared, unverified actual spectral-page carrier dictionary under
restriction of field scalars. All quotient and differential squares are
proved on genuine representatives, without comparison assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  (C : BoundedWeightedCochain S)

theorem restricted_spectralBoundaries_mem_iff (r : ℕ) (a n : ℤ)
    (x : (restrict f C).weighted.complex.X n) :
    x ∈ (restrict f C).weighted.spectralBoundaries r a n ↔
      x ∈ C.weighted.spectralBoundaries r a n := by
  simp only [WeightedCochainComplex.spectralBoundaries,Submodule.mem_sup,Submodule.mem_map]
  rfl

def restrictedPageNumeratorMap (r : ℕ) (a n : ℤ) :
    (restrict f C).weighted.spectralCycles r a n →ₗ[K]
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (C.weighted.SpectralPage r a n)) where
  toFun x := gradedClass (C.weighted.spectralCycles r a n)
    (C.weighted.spectralBoundaries r a n) ⟨x.val,x.property⟩
  map_add' x y := (gradedClass _ _).map_add _ _
  map_smul' k x := by
    change gradedClass (C.weighted.spectralCycles r a n) (C.weighted.spectralBoundaries r a n)
      ⟨@SMul.smul S (C.weighted.complex.X n) inferInstance (f k) x.val,_⟩ =
        @SMul.smul S (C.weighted.SpectralPage r a n) inferInstance (f k)
          (gradedClass (C.weighted.spectralCycles r a n) (C.weighted.spectralBoundaries r a n) ⟨x.val,x.property⟩)
    exact (gradedClass _ _).map_smul (f k) _

def restrictedPageMap (r : ℕ) (a n : ℤ) :
    (restrict f C).weighted.SpectralPage r a n →ₗ[K]
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (C.weighted.SpectralPage r a n)) :=
  (relativeSubspace ((restrict f C).weighted.spectralCycles r a n)
    ((restrict f C).weighted.spectralBoundaries r a n)).liftQ
    (restrictedPageNumeratorMap f C r a n) (by
      intro x hx
      change gradedClass (C.weighted.spectralCycles r a n)
        (C.weighted.spectralBoundaries r a n) ⟨x.val,x.property⟩=0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change x.val ∈ C.weighted.spectralBoundaries r a n
      change x.val ∈ (restrict f C).weighted.spectralBoundaries r a n at hx
      exact (restricted_spectralBoundaries_mem_iff f C r a n x.val).mp hx)

@[simp] theorem restrictedPageMap_class (r : ℕ) (a n : ℤ)
    (x : (restrict f C).weighted.spectralCycles r a n) :
    restrictedPageMap f C r a n (gradedClass _ _ x) =
      gradedClass (C.weighted.spectralCycles r a n)
        (C.weighted.spectralBoundaries r a n) ⟨x.val,x.property⟩ := rfl

theorem restrictedPageMap_bijective (r : ℕ) (a n : ℤ) :
    Function.Bijective (restrictedPageMap f C r a n) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨x,rfl⟩ := (relativeSubspace ((restrict f C).weighted.spectralCycles r a n)
      ((restrict f C).weighted.spectralBoundaries r a n)).mkQ_surjective z
    have hz' : gradedClass (C.weighted.spectralCycles r a n)
        (C.weighted.spectralBoundaries r a n) ⟨x.val,x.property⟩ = 0 := hz
    have hx := (Submodule.Quotient.mk_eq_zero
      (relativeSubspace (C.weighted.spectralCycles r a n)
        (C.weighted.spectralBoundaries r a n))).mp hz'
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change x.val ∈ (restrict f C).weighted.spectralBoundaries r a n
    exact (restricted_spectralBoundaries_mem_iff f C r a n x.val).mpr hx
  · intro z
    obtain ⟨x,rfl⟩ := (relativeSubspace (C.weighted.spectralCycles r a n)
      (C.weighted.spectralBoundaries r a n)).mkQ_surjective z
    exact ⟨gradedClass ((restrict f C).weighted.spectralCycles r a n)
      ((restrict f C).weighted.spectralBoundaries r a n) ⟨x.val,x.property⟩,rfl⟩

def restrictedPageEquiv (r : ℕ) (a n : ℤ) :
    (restrict f C).weighted.SpectralPage r a n ≃ₗ[K]
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (C.weighted.SpectralPage r a n)) :=
  LinearEquiv.ofBijective (restrictedPageMap f C r a n) (restrictedPageMap_bijective f C r a n)

theorem restrictedPage_differential (r : ℕ) (a n : ℤ) :
    ModuleCat.ofHom ((restrict f C).weighted.spectralDifferential r a n) ≫
      ModuleCat.ofHom (restrictedPageEquiv f C r (a-(r:ℤ)) (n+1)).toLinearMap =
    ModuleCat.ofHom (restrictedPageEquiv f C r a n).toLinearMap ≫
      (ModuleCat.restrictScalars f).map (ModuleCat.ofHom (C.weighted.spectralDifferential r a n)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace ((restrict f C).weighted.spectralCycles r a n)
    ((restrict f C).weighted.spectralBoundaries r a n)).mkQ_surjective x
  rfl
end CodexAIGC.MixedHodge.BoundedWeightedCochain
