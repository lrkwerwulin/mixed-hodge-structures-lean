import CodexAIGCStationarySpectralConvergence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.StationarySpectralClasses
open MixedHodge StationarySpectralConvergence
variable {K : Type} [Field K] {C : WeightedCochainComplex K}

def cycleVector (r : ℕ) {a n : ℤ} (v : C.stableCycles a n) : C.spectralCycles r a n :=
  ⟨v.val,v.property.1,by
    change (C.complex.d n (n+1)).hom v.val ∈ (C.weight (n+1)).step (a-(r : ℤ))
    rw [v.property.2]
    exact Submodule.zero_mem _⟩

def cycleClass (r : ℕ) {a n : ℤ} (v : C.stableCycles a n) : C.SpectralPage r a n :=
  gradedClass _ _ (cycleVector r v)

theorem zeroNext_cycle (h : ZeroDifferentials C) (r : ℕ) (hr : 1 ≤ r)
    {a n : ℤ} (v : C.stableCycles a n) :
    C.zeroNextPageEquiv r a n (h r hr a n) (incoming_zero h r hr a n)
      (cycleClass (r+1) v) = cycleClass r v := by
  let P := LinearMap.range (C.pageIncomingToCycles r a n)
  have hP : P = ⊥ := by
    have hf : C.pageIncomingToCycles r a n = 0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change C.spectralIncoming r a n x = 0
      rw [incoming_zero h r hr a n,LinearMap.zero_apply]
    dsimp only [P]
    rw [hf,LinearMap.range_zero]
  let x := C.nextCyclesToPageCycles r a n (cycleVector (r+1) v)
  have hq := Submodule.quotEquivOfEqBot_apply_mk P hP x
  exact congrArg Subtype.val hq

theorem pageToOne_cycle (h : ZeroDifferentials C) (m : ℕ) {a n : ℤ}
    (v : C.stableCycles a n) :
    pageToOne h m a n (cycleClass (m+1) v) = cycleClass 1 v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change pageToOne h m a n
      (C.zeroNextPageEquiv (m+1) a n _ _ (cycleClass (m+1+1) v)) = _
    rw [zeroNext_cycle h (m+1) (by omega),ih]

theorem graded_cast_class {V : Type*} [AddCommGroup V] [Module K V]
    (P Q P' Q' : Submodule K V) (hP : P = P') (hQ : Q = Q') (v : P) :
    LinearEquiv.cast (R := K) (M := fun t : Submodule K V × Submodule K V => GradedQuotient t.1 t.2)
      (i := (P,Q)) (j := (P',Q')) (Prod.ext hP hQ) (gradedClass P Q v) =
      gradedClass P' Q' ⟨v.val,hP ▸ v.property⟩ := by
  subst P'
  subst Q'
  rfl

theorem stable_cycle (r : ℕ) (a n : ℤ)
    (hZ : C.spectralCycles r a n = C.stableCycles a n)
    (hB : C.spectralBoundaries r a n = C.stableBoundaries a n)
    (v : C.stableCycles a n) :
    C.pageGradedHomologyEquiv r a n hZ hB (cycleClass r v) = C.stableToGradedMap a n v := by
  change C.stablePageGradedHomologyEquiv a n
    (LinearEquiv.cast (R := K) (M := fun t : Submodule K (C.complex.X n) × Submodule K (C.complex.X n) =>
      GradedQuotient t.1 t.2)
      (i := (C.spectralCycles r a n,C.spectralBoundaries r a n))
      (j := (C.stableCycles a n,C.stableBoundaries a n)) (Prod.ext hZ hB)
      (gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n) (cycleVector r v))) = _
  have hc := graded_cast_class (C.spectralCycles r a n) (C.spectralBoundaries r a n)
    (C.stableCycles a n) (C.stableBoundaries a n) hZ hB (cycleVector r v)
  exact congrArg (C.stablePageGradedHomologyEquiv a n) hc

theorem oneToGraded_cycle (h : ZeroDifferentials C) {a n : ℤ} (v : C.stableCycles a n) :
    oneToGraded h a n (cycleClass 1 v) = C.stableToGradedMap a n v := by
  let R := Classical.choose (C.eventually_stable a n)
  have hR := Classical.choose_spec (C.eventually_stable a n)
  have hZB := hR (R+1) (by omega)
  have hc := pageToOne_cycle h R v
  have hi : (pageToOne h R a n).symm (cycleClass 1 v) = cycleClass (R+1) v := by
    rw [← hc,LinearEquiv.symm_apply_apply]
  change C.pageGradedHomologyEquiv (R+1) a n hZB.1 hZB.2
    ((pageToOne h R a n).symm (cycleClass 1 v)) = _
  rw [hi]
  exact stable_cycle (R+1) a n hZB.1 hZB.2 v

theorem cycleClass_surjective (h : ZeroDifferentials C) (a n : ℤ) :
    Function.Surjective (cycleClass 1 : C.stableCycles a n → C.SpectralPage 1 a n) := by
  intro y
  obtain ⟨v,hv⟩ := C.stableToGradedMap_surjective a n (oneToGraded h a n y)
  refine ⟨v,(oneToGraded h a n).injective ?_⟩
  exact (oneToGraded_cycle h v).trans hv

end CodexAIGC.StationarySpectralClasses
