import CodexAIGCBoundedWeightedRestriction

/-! Actual Gr commutes with native restriction of scalar dictionaries.
Every component is obtained from the true numerator/denominator quotient.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S) (C : BoundedWeightedCochain S)

def restrictedGradedNumeratorMap (a i : ℤ) :
    ((restrict f C).weighted.weight i).step a →ₗ[K]
      (ModuleCat.restrictScalars f).obj ((C.graded a).complex.X i) where
  toFun x := gradedClass ((C.weighted.weight i).step a) ((C.weighted.weight i).step (a-1))
    ⟨x.val,x.property⟩
  map_add' x y := by
    exact (gradedClass ((C.weighted.weight i).step a)
      ((C.weighted.weight i).step (a-1))).map_add _ _
  map_smul' k x := by
    change gradedClass ((C.weighted.weight i).step a) ((C.weighted.weight i).step (a-1))
      ⟨@SMul.smul S (C.weighted.complex.X i) inferInstance (f k) x.val,_⟩ = f k •
      gradedClass ((C.weighted.weight i).step a) ((C.weighted.weight i).step (a-1)) ⟨x.val,_⟩
    exact (gradedClass ((C.weighted.weight i).step a)
      ((C.weighted.weight i).step (a-1))).map_smul (f k) _

def restrictedGradedMap (a i : ℤ) :
    ((restrict f C).weighted.weight i).Graded a →ₗ[K]
      (ModuleCat.restrictScalars f).obj ((C.graded a).complex.X i) :=
  (((restrict f C).weighted.weight i).gradedDenominator a).liftQ
    (restrictedGradedNumeratorMap f C a i) (by
      intro x hx
      change gradedClass ((C.weighted.weight i).step a) ((C.weighted.weight i).step (a-1))
        ⟨x.val,x.property⟩ = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx)

@[simp] theorem restrictedGradedMap_class (a i : ℤ)
    (x : ((restrict f C).weighted.weight i).step a) :
    restrictedGradedMap f C a i
      (gradedClass (((restrict f C).weighted.weight i).step a)
        (((restrict f C).weighted.weight i).step (a-1)) x) =
    gradedClass ((C.weighted.weight i).step a) ((C.weighted.weight i).step (a-1))
      ⟨x.val,x.property⟩ := rfl

theorem restrictedGradedMap_injective (a i : ℤ) :
    Function.Injective (restrictedGradedMap f C a i) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨x,rfl⟩ := (((restrict f C).weighted.weight i).gradedDenominator a).mkQ_surjective z
  have hz' : gradedClass ((C.weighted.weight i).step a)
      ((C.weighted.weight i).step (a-1)) ⟨x.val,x.property⟩ = 0 := hz
  have hx' : (⟨x.val,x.property⟩ : (C.weighted.weight i).step a) ∈
      (C.weighted.weight i).gradedDenominator a :=
    (Submodule.Quotient.mk_eq_zero _).mp hz'
  have hx : x.val ∈ (C.weighted.weight i).step (a-1) := hx'
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

theorem restrictedGradedMap_surjective (a i : ℤ) :
    Function.Surjective (restrictedGradedMap f C a i) := by
  intro z
  obtain ⟨x,rfl⟩ := ((C.weighted.weight i).gradedDenominator a).mkQ_surjective z
  exact ⟨gradedClass (((restrict f C).weighted.weight i).step a)
    (((restrict f C).weighted.weight i).step (a-1)) ⟨x.val,x.property⟩,rfl⟩

def restrictedGradedEquiv (a i : ℤ) :
    ((restrict f C).weighted.weight i).Graded a ≃ₗ[K]
      (ModuleCat.restrictScalars f).obj ((C.graded a).complex.X i) :=
  LinearEquiv.ofBijective (restrictedGradedMap f C a i)
    ⟨restrictedGradedMap_injective f C a i,restrictedGradedMap_surjective f C a i⟩

def restrictedGradedComplexIso (a : ℤ) :
    ((restrict f C).graded a).complex ≅
      ((restrictBoundedCochain f).obj (C.graded a)).complex :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (restrictedGradedEquiv f C a i).toModuleIso)
    (by
      intro i j hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      obtain ⟨x,rfl⟩ := (((restrict f C).weighted.weight i).gradedDenominator a).mkQ_surjective z
      rfl)
end CodexAIGC.MixedHodge.BoundedWeightedCochain