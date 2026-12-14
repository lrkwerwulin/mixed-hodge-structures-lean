import CodexAIGCBoundedWeightedRestriction
import CodexAIGCGenericStablePageFunctor

/-! Prepared, unverified actual spectral-page carrier dictionary under
restriction of field scalars. All quotient and differential squares are
proved on genuine representatives, without comparison assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  (C : BoundedWeightedCochain S)

theorem restricted_stableBoundaries_mem_iff (a n : ℤ)
    (x : (restrict f C).weighted.complex.X n) :
    x ∈ (restrict f C).weighted.stableBoundaries a n ↔
      x ∈ C.weighted.stableBoundaries a n := by
  simp only [WeightedCochainComplex.stableBoundaries,Submodule.mem_sup,LinearMap.mem_range]
  rfl

def restrictedStablePageNumeratorMap (a n : ℤ) :
    (restrict f C).weighted.stableCycles a n →ₗ[K]
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (C.weighted.StablePage a n)) where
  toFun x := gradedClass (C.weighted.stableCycles a n)
    (C.weighted.stableBoundaries a n) ⟨x.val,x.property⟩
  map_add' x y := (gradedClass _ _).map_add _ _
  map_smul' k x := by
    change gradedClass (C.weighted.stableCycles a n) (C.weighted.stableBoundaries a n)
      ⟨@SMul.smul S (C.weighted.complex.X n) inferInstance (f k) x.val,_⟩ =
        @SMul.smul S (C.weighted.StablePage a n) inferInstance (f k)
          (gradedClass (C.weighted.stableCycles a n) (C.weighted.stableBoundaries a n) ⟨x.val,x.property⟩)
    exact (gradedClass _ _).map_smul (f k) _

def restrictedStablePageMap (a n : ℤ) :
    (restrict f C).weighted.StablePage a n →ₗ[K]
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (C.weighted.StablePage a n)) :=
  (relativeSubspace ((restrict f C).weighted.stableCycles a n)
    ((restrict f C).weighted.stableBoundaries a n)).liftQ
    (restrictedStablePageNumeratorMap f C a n) (by
      intro x hx
      change gradedClass (C.weighted.stableCycles a n)
        (C.weighted.stableBoundaries a n) ⟨x.val,x.property⟩=0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change x.val ∈ C.weighted.stableBoundaries a n
      change x.val ∈ (restrict f C).weighted.stableBoundaries a n at hx
      exact (restricted_stableBoundaries_mem_iff f C a n x.val).mp hx)

@[simp] theorem restrictedStablePageMap_class (a n : ℤ)
    (x : (restrict f C).weighted.stableCycles a n) :
    restrictedStablePageMap f C a n (gradedClass _ _ x) =
      gradedClass (C.weighted.stableCycles a n)
        (C.weighted.stableBoundaries a n) ⟨x.val,x.property⟩ := rfl

theorem restrictedStablePageMap_bijective (a n : ℤ) :
    Function.Bijective (restrictedStablePageMap f C a n) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨x,rfl⟩ := (relativeSubspace ((restrict f C).weighted.stableCycles a n)
      ((restrict f C).weighted.stableBoundaries a n)).mkQ_surjective z
    have hz' : gradedClass (C.weighted.stableCycles a n)
        (C.weighted.stableBoundaries a n) ⟨x.val,x.property⟩ = 0 := hz
    have hx := (Submodule.Quotient.mk_eq_zero
      (relativeSubspace (C.weighted.stableCycles a n)
        (C.weighted.stableBoundaries a n))).mp hz'
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change x.val ∈ (restrict f C).weighted.stableBoundaries a n
    exact (restricted_stableBoundaries_mem_iff f C a n x.val).mpr hx
  · intro z
    obtain ⟨x,rfl⟩ := (relativeSubspace (C.weighted.stableCycles a n)
      (C.weighted.stableBoundaries a n)).mkQ_surjective z
    exact ⟨gradedClass ((restrict f C).weighted.stableCycles a n)
      ((restrict f C).weighted.stableBoundaries a n) ⟨x.val,x.property⟩,rfl⟩

def restrictedStablePageEquiv (a n : ℤ) :
    (restrict f C).weighted.StablePage a n ≃ₗ[K]
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (C.weighted.StablePage a n)) :=
  LinearEquiv.ofBijective (restrictedStablePageMap f C a n) (restrictedStablePageMap_bijective f C a n)


end CodexAIGC.MixedHodge.BoundedWeightedCochain
