import CodexAIGCGenericCohomologyMaps

/-! Prepared, unverified spectral comparison on actual bounded-weight
complexes. E1 bijectivity propagates through true page homology and reaches
actual GrW cohomology. No finite-dimensionality hypothesis is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.WeightedCochainComplex.Map
open CategoryTheory
variable {K : Type*} [Field K] {C D : WeightedCochainComplex K}
  (f : WeightedCochainComplex.Map C D)

private theorem quotientCast_naturality {K V U : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    (P Q A B : Submodule K V) (P' Q' A' B' : Submodule K U)
    (h : (P,Q)=(A,B)) (h' : (P',Q')=(A',B')) (g : V →ₗ[K] U)
    (hP : ∀ x,x∈P → g x∈P') (hQ : ∀ x,x∈Q → g x∈Q')
    (hA : ∀ x,x∈A → g x∈A') (hB : ∀ x,x∈B → g x∈B') :
    (LinearEquiv.cast (M:=fun t : Submodule K U × Submodule K U => GradedQuotient t.1 t.2) h').toLinearMap.comp
      (gradedMap P Q P' Q' g hP hQ) =
    (gradedMap A B A' B' g hA hB).comp
      (LinearEquiv.cast (M:=fun t : Submodule K V × Submodule K V => GradedQuotient t.1 t.2) h).toLinearMap := by
  have hPA : P = A := congrArg Prod.fst h
  have hQB : Q = B := congrArg Prod.snd h
  have hPAx : P' = A' := congrArg Prod.fst h'
  have hQBx : Q' = B' := congrArg Prod.snd h'
  subst A
  subst B
  subst A'
  subst B'
  rfl
theorem spectralMap_succ_bijective (r : ℕ)
    (h : ∀ a n : ℤ, Function.Bijective (f.spectralMap r a n)) (a n : ℤ) :
    Function.Bijective (f.spectralMap (r+1) a n) := by
  constructor
  · apply f.spectralMap_succ_injective
    apply f.pageCohomologyMap_injective_of_strict r a n (h a n).1
    rw [LinearMap.range_eq_top_of_surjective _ (h (a+(r:ℤ)) (n-1)).2,
      LinearMap.range_eq_top_of_surjective _ (h a n).2]
    simp only [Submodule.map_top,inf_top_eq]
  · apply f.spectralMap_succ_surjective
    apply f.pageCohomologyMap_surjective_of_strict r a n (h a n).2
    rw [LinearMap.ker_eq_bot.mpr (h a n).1,
      LinearMap.ker_eq_bot.mpr (h (a-(r:ℤ)) (n+1)).1]
    simp only [Submodule.map_bot,inf_bot_eq]

theorem spectralMap_bijective_from_eOne
    (h : ∀ a n : ℤ, Function.Bijective (f.spectralMap 1 a n))
    (t : ℕ) (a n : ℤ) : Function.Bijective (f.spectralMap (t+1) a n) := by
  induction t generalizing a n with
  | zero => exact h a n
  | succ t ih => exact f.spectralMap_succ_bijective (t+1) ih a n

theorem spectralPageStabilityEquiv_natural (r : ℕ) (a n : ℤ)
    (hZC : C.spectralCycles r a n=C.stableCycles a n)
    (hBC : C.spectralBoundaries r a n=C.stableBoundaries a n)
    (hZD : D.spectralCycles r a n=D.stableCycles a n)
    (hBD : D.spectralBoundaries r a n=D.stableBoundaries a n) :
    (D.pageStabilityEquiv r a n hZD hBD).toLinearMap.comp (f.spectralMap r a n) =
      (f.stablePageMap a n).comp (C.pageStabilityEquiv r a n hZC hBC).toLinearMap := by
  exact quotientCast_naturality
    (C.spectralCycles r a n) (C.spectralBoundaries r a n) (C.stableCycles a n) (C.stableBoundaries a n)
    (D.spectralCycles r a n) (D.spectralBoundaries r a n) (D.stableCycles a n) (D.stableBoundaries a n)
    (Prod.ext hZC hBC) (Prod.ext hZD hBD) (f.chainMap.f n).hom
    (f.preserves_cycles r a n) (f.preserves_boundaries r a n)
    (f.preserves_stableCycles a n) (f.preserves_stableBoundaries a n)

theorem stablePageMap_bijective_of_eOne
    (h : ∀ a n : ℤ, Function.Bijective (f.spectralMap 1 a n)) (a n : ℤ) :
    Function.Bijective (f.stablePageMap a n) := by
  obtain ⟨RC,hC⟩ := C.eventually_stable a n
  obtain ⟨RD,hD⟩ := D.eventually_stable a n
  let r := max 1 (max RC RD)
  have hr : 1 ≤ r := le_max_left _ _
  obtain ⟨hZC,hBC⟩ := hC r (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨hZD,hBD⟩ := hD r (le_trans (le_max_right _ _) (le_max_right _ _))
  let eC := C.pageStabilityEquiv r a n hZC hBC
  let eD := D.pageStabilityEquiv r a n hZD hBD
  have hbij : Function.Bijective (f.spectralMap r a n) := by
    have hh := f.spectralMap_bijective_from_eOne h (r-1) a n
    rw [Nat.sub_add_cancel hr] at hh
    exact hh
  have hn := f.spectralPageStabilityEquiv_natural r a n hZC hBC hZD hBD
  constructor
  · intro x y hxy
    apply eC.symm.injective
    apply hbij.1
    apply eD.injective
    have hx := LinearMap.congr_fun hn (eC.symm x)
    have hy := LinearMap.congr_fun hn (eC.symm y)
    change eD (f.spectralMap r a n (eC.symm x))=f.stablePageMap a n (eC (eC.symm x)) at hx
    change eD (f.spectralMap r a n (eC.symm y))=f.stablePageMap a n (eC (eC.symm y)) at hy
    simp only [LinearEquiv.apply_symm_apply] at hx hy
    exact hx.trans (hxy.trans hy.symm)
  · intro y
    obtain ⟨x,hx⟩ := hbij.2 (eD.symm y)
    refine ⟨eC x,?_⟩
    have hh := LinearMap.congr_fun hn x
    change eD (f.spectralMap r a n x)=f.stablePageMap a n (eC x) at hh
    rw [hx,LinearEquiv.apply_symm_apply] at hh
    exact hh.symm

theorem cohomologyGradedMap_bijective_of_eOne
    (h : ∀ a n : ℤ, Function.Bijective (f.spectralMap 1 a n)) (a n : ℤ) :
    Function.Bijective (f.cohomologyGradedMap a n) := by
  have hs := f.stablePageMap_bijective_of_eOne h a n
  let eC := C.stablePageGradedHomologyEquiv a n
  let eD := D.stablePageGradedHomologyEquiv a n
  have hn := f.stablePageGradedHomologyEquiv_natural a n
  constructor
  · intro x y hxy
    apply eC.symm.injective
    apply hs.1
    apply eD.injective
    have hx := LinearMap.congr_fun hn (eC.symm x)
    have hy := LinearMap.congr_fun hn (eC.symm y)
    change eD (f.stablePageMap a n (eC.symm x))=f.cohomologyGradedMap a n (eC (eC.symm x)) at hx
    change eD (f.stablePageMap a n (eC.symm y))=f.cohomologyGradedMap a n (eC (eC.symm y)) at hy
    simp only [LinearEquiv.apply_symm_apply] at hx hy
    exact hx.trans (hxy.trans hy.symm)
  · intro y
    obtain ⟨x,hx⟩ := hs.2 (eD.symm y)
    refine ⟨eC x,?_⟩
    have hh := LinearMap.congr_fun hn x
    change eD (f.stablePageMap a n x)=f.cohomologyGradedMap a n (eC x) at hh
    rw [hx,LinearEquiv.apply_symm_apply] at hh
    exact hh.symm
end CodexAIGC.MixedHodge.WeightedCochainComplex.Map
