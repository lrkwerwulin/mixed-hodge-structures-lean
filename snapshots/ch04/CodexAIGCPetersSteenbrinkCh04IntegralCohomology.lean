import CodexAIGCPetersSteenbrinkCh04Sec05Invariance
import CodexAIGCFieldMixedTransport
import CodexAIGCIntegralStructures
import CodexAIGCCanonicalCoefficientFlatness
import CodexAIGCFieldRationalMixedPresentation
import CodexAIGCRationalTensorTorsion
import CodexAIGCOrdinaryCoefficientPullbackNaturality

/-!
Integral cohomology in IV.2, IV.11 and IV.18.  The carrier is the actual
constant-sheaf cohomology H^k(U,Z), including torsion.  Its rationalization
is compared to H^k(U,Q) by the existing coefficient-extension mate.
No injectivity of H^k(U,Z) -> H^k(U,Q) is assumed.

All geometric finiteness, scalar-comparison and preservation results that
are not proved below remain explicit proof obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

theorem integralToRational_flat : (algebraMap ℤ ℚ).Flat := by
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- The actual extension-of-coefficients map, before any finiteness assumption. -/
def ordinaryIntegralRationalization (T : TopCat) (k : ℤ) :
    ℚ ⊗[ℤ] (ordinaryCohomology ℤ T k) →ₗ[ℚ] ordinaryCohomology ℚ T k :=
  (ordinaryCoefficientComparison T (algebraMap ℤ ℚ)
    integralToRational_flat k).hom.comp
      (NativeScalarExtension.tensorEquiv (S := ℚ) (ordinaryCohomology ℤ T k)).symm.toLinearMap

theorem ordinaryIntegralRationalization_natural {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    (ordinaryIntegralRationalization S k).comp
      ((ordinaryContinuousPullback ℤ f k).hom.baseChange ℚ) =
    (ordinaryContinuousPullback ℚ f k).hom.comp
      (ordinaryIntegralRationalization T k) := by
  let E := NativeScalarExtension.tensorEquiv (S := ℚ) (ordinaryCohomology ℤ T k)
  let E' := NativeScalarExtension.tensorEquiv (S := ℚ) (ordinaryCohomology ℤ S k)
  let P := ordinaryContinuousPullback ℤ f k
  have ht (x : ℚ ⊗[ℤ] (ordinaryCohomology ℤ T k)) :
      (ModuleCat.extendScalars (algebraMap ℤ ℚ)).map P (E.symm x) =
        E'.symm (P.hom.baseChange ℚ x) := by
    apply E'.injective
    rw [E'.apply_symm_apply]
    have h := NativeScalarExtension.tensorEquiv_naturality (S := ℚ) P (E.symm x)
    change E' ((ModuleCat.extendScalars (algebraMap ℤ ℚ)).map P (E.symm x)) =
      P.hom.baseChange ℚ (E (E.symm x)) at h
    rw [E.apply_symm_apply] at h
    exact h
  have hn := OrdinaryCoefficientPullbackNaturality.naturality
    (algebraMap ℤ ℚ) integralToRational_flat f k
  apply LinearMap.ext
  intro x
  change (ordinaryCoefficientComparison S (algebraMap ℤ ℚ) integralToRational_flat k)
      (E'.symm (P.hom.baseChange ℚ x)) =
    (ordinaryContinuousPullback ℚ f k)
      ((ordinaryCoefficientComparison T (algebraMap ℤ ℚ) integralToRational_flat k) (E.symm x))
  rw [← ht]
  exact congrArg (fun m => m (E.symm x)) hn

instance integralVarietyCohomologyFinite (U : SmoothVariety) (k : ℤ) :
    Module.Finite ℤ (ordinaryCohomology ℤ U.analytic.space k) := by sorry

theorem varietyIntegralRationalization_bijective (U : SmoothVariety) (k : ℤ) :
    Function.Bijective (ordinaryIntegralRationalization U.analytic.space k) := by sorry

/-- This equivalence is fixed by the coefficient mate, not by a choice of basis. -/
def varietyIntegralRationalizationIso (U : SmoothVariety) (k : ℤ) :
    ℚ ⊗[ℤ] (ordinaryCohomology ℤ U.analytic.space k) ≃ₗ[ℚ]
      ordinaryCohomology ℚ U.analytic.space k :=
  LinearEquiv.ofBijective (ordinaryIntegralRationalization U.analytic.space k)
    (varietyIntegralRationalization_bijective U k)

@[simp] theorem varietyIntegralRationalizationIso_linear (U : SmoothVariety) (k : ℤ) :
    (varietyIntegralRationalizationIso U k).toLinearMap =
      ordinaryIntegralRationalization U.analytic.space k := rfl

/-- Adapter to the existing integral-MHS API.  Both filtrations are unchanged;
the two presentations of conjugation/graded purity must still be compared. -/
def rationalMixedHodgePresentation {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (H : FieldMixedHodgeStructure ℚ V) :
    MixedHodgeStructure V where
  weight := H.weight
  hodge := H.hodge
  graded_pure := by intro n; exact FieldRationalMixedPresentation.graded_pure H n

def integralVarietyMHSFromCompactification {U : SmoothVariety}
    (C : GoodCompactification U) (k : ℤ) :
    IntegralMixedHodgeStructure (ordinaryCohomology ℤ U.analytic.space k) where
  rational := rationalMixedHodgePresentation
    ((varietyMHSFromCompactification C k).transport (varietyIntegralRationalizationIso U k))

/-- IV.18 on the original integer group, not merely on its torsion-free quotient. -/
theorem integral_proposition_4_18_independence {U : SmoothVariety}
    (C E : GoodCompactification U) (k : ℤ) :
    integralVarietyMHSFromCompactification C k =
      integralVarietyMHSFromCompactification E k := by
  unfold integralVarietyMHSFromCompactification
  rw [proposition_4_18_independence C E k]

def integralVarietyMHS (U : SmoothVariety) (k : ℤ) :
    IntegralMixedHodgeStructure (ordinaryCohomology ℤ U.analytic.space k) :=
  integralVarietyMHSFromCompactification (selectedGoodCompactification U) k

theorem integralVarietyMHS_weight (U : SmoothVariety) (k m : ℤ) :
    ((integralVarietyMHS U k).rational.weight.step m).map
      (varietyIntegralRationalizationIso U k).toLinearMap =
      (varietyMHS U k).weight.step m := by
  change (((varietyMHS U k).weight.step m).comap
    (varietyIntegralRationalizationIso U k).toLinearMap).map
      (varietyIntegralRationalizationIso U k).toLinearMap = _
  exact Submodule.map_comap_eq_of_surjective (varietyIntegralRationalizationIso U k).surjective _

theorem integralVarietyMHS_hodge (U : SmoothVariety) (k p : ℤ) :
    ((integralVarietyMHS U k).rational.hodge.step p).map
      ((varietyIntegralRationalizationIso U k).toLinearMap.baseChange ℂ) =
      (varietyMHS U k).hodge.step p := by
  change (((varietyMHS U k).hodge.step p).comap
    ((varietyIntegralRationalizationIso U k).toLinearMap.baseChange ℂ)).map
      ((varietyIntegralRationalizationIso U k).toLinearMap.baseChange ℂ) = _
  exact Submodule.map_comap_eq_of_surjective
    (LinearMap.baseChange_surjective ℂ (varietyIntegralRationalizationIso U k).surjective) _

/-- The integer pullback retains its actual action on torsion. -/
def integralVarietyHodgePullback {U V : SmoothVariety}
    (f : VarietyMorphism U V) (k : ℤ) :
    IntegralMixedHodgeMorphism (integralVarietyMHS V k) (integralVarietyMHS U k) where
  linear := (ordinaryContinuousPullback ℤ f.analyticMap k).hom
  weight_preserves := by
    intro n
    rintro x ⟨y, hy, rfl⟩
    change (varietyIntegralRationalizationIso V k) y ∈ (varietyMHS V k).weight.step n at hy
    change (varietyIntegralRationalizationIso U k)
      (((ordinaryContinuousPullback ℤ f.analyticMap k).hom.baseChange ℚ) y) ∈
        (varietyMHS U k).weight.step n
    have hn := LinearMap.congr_fun (ordinaryIntegralRationalization_natural f.analyticMap k) y
    change (varietyIntegralRationalizationIso U k)
      (((ordinaryContinuousPullback ℤ f.analyticMap k).hom.baseChange ℚ) y) =
        (ordinaryContinuousPullback ℚ f.analyticMap k).hom ((varietyIntegralRationalizationIso V k) y) at hn
    rw [hn]
    exact (varietyHodgePullback f k).weight_preserves n ⟨_, hy, rfl⟩
  hodge_preserves := by
    intro p
    rintro x ⟨y, hy, rfl⟩
    change ((varietyIntegralRationalizationIso V k).toLinearMap.baseChange ℂ) y ∈
      (varietyMHS V k).hodge.step p at hy
    change ((varietyIntegralRationalizationIso U k).toLinearMap.baseChange ℂ)
      ((((ordinaryContinuousPullback ℤ f.analyticMap k).hom.baseChange ℚ).baseChange ℂ) y) ∈
        (varietyMHS U k).hodge.step p
    have hn := congrArg (fun t => t.baseChange ℂ)
      (ordinaryIntegralRationalization_natural f.analyticMap k)
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hn
    have hv := LinearMap.congr_fun hn y
    have hv' : ((varietyIntegralRationalizationIso U k).toLinearMap.baseChange ℂ)
        ((((ordinaryContinuousPullback ℤ f.analyticMap k).hom.baseChange ℚ).baseChange ℂ) y) =
      ((ordinaryContinuousPullback ℚ f.analyticMap k).hom.baseChange ℂ)
        (((varietyIntegralRationalizationIso V k).toLinearMap.baseChange ℂ) y) := hv
    have hp : ((ordinaryContinuousPullback ℚ f.analyticMap k).hom.baseChange ℂ)
        (((varietyIntegralRationalizationIso V k).toLinearMap.baseChange ℂ) y) ∈
      (varietyMHS U k).hodge.step p :=
      (varietyHodgePullback f k).hodge_preserves p ⟨_, hy, rfl⟩
    exact hv'.symm ▸ hp

theorem integral_proposition_4_18_functorial {U V : SmoothVariety}
    (f : VarietyMorphism U V) (k : ℤ) :
    ∃ g : IntegralMixedHodgeMorphism (integralVarietyMHS V k) (integralVarietyMHS U k),
      g.linear = (ordinaryContinuousPullback ℤ f.analyticMap k).hom :=
  ⟨integralVarietyHodgePullback f k, rfl⟩

theorem integralVarietyHodgePullback_rational {U V : SmoothVariety}
    (f : VarietyMorphism U V) (k : ℤ) :
    (varietyIntegralRationalizationIso U k).toLinearMap.comp
      ((integralVarietyHodgePullback f k).linear.baseChange ℚ) =
    (varietyHodgePullback f k).linear.comp
      (varietyIntegralRationalizationIso V k).toLinearMap :=
  ordinaryIntegralRationalization_natural f.analyticMap k

theorem integralVarietyHodgePullback_id (U : SmoothVariety) (k : ℤ) :
    integralVarietyHodgePullback (VarietyMorphism.identity U) k =
      IntegralMixedHodgeMorphism.id (integralVarietyMHS U k) := by
  have he : ∀ (g h : IntegralMixedHodgeMorphism (integralVarietyMHS U k) (integralVarietyMHS U k)),
      g.linear = h.linear → g = h := by
    intro g h he
    cases g; cases h; cases he; rfl
  apply he
  exact congrArg (fun t => t.hom) (ordinaryContinuousPullback_id ℤ U.analytic.space k)

theorem integralVarietyHodgePullback_comp {U V W : SmoothVariety}
    (f : VarietyMorphism U V) (g : VarietyMorphism V W) (k : ℤ) :
    integralVarietyHodgePullback (f.compose g) k =
      IntegralMixedHodgeMorphism.comp (integralVarietyHodgePullback f k)
        (integralVarietyHodgePullback g k) := by
  have he : ∀ (a b : IntegralMixedHodgeMorphism (integralVarietyMHS W k) (integralVarietyMHS U k)),
      a.linear = b.linear → a = b := by
    intro a b he
    cases a; cases b; cases he; rfl
  apply he
  exact congrArg (fun t => t.hom) (ordinaryContinuousPullback_comp ℤ f.analyticMap g.analyticMap k)

/-- Rationalization kills exactly torsion; the integral carrier is kept intact. -/
theorem integralCohomology_rationalization_kernel (U : SmoothVariety) (k : ℤ)
    (x : ordinaryCohomology ℤ U.analytic.space k) :
    ordinaryIntegralRationalization U.analytic.space k ((1 : ℚ) ⊗ₜ[ℤ] x) = 0 ↔
      ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  have h : ordinaryIntegralRationalization U.analytic.space k ((1 : ℚ) ⊗ₜ[ℤ] x) = 0 ↔
      (1 : ℚ) ⊗ₜ[ℤ] x = 0 := by
    rw [← map_zero (ordinaryIntegralRationalization U.analytic.space k)]
    exact (varietyIntegralRationalization_bijective U k).1.eq_iff
  exact h.trans (CodexAIGC.RationalTensorTorsion.one_tmul_eq_zero_iff x)

theorem integralProjectiveCohomology_pure (X : ProjectiveVariety) (k m : ℤ) :
    (integralVarietyMHS X.variety k).rational.weight.step m =
      if m < k then ⊥ else ⊤ := by
  change ((varietyMHS X.variety k).weight.step m).comap
    (varietyIntegralRationalizationIso X.variety k).toLinearMap = _
  rw [projectiveCohomology_pure X k m]
  split_ifs
  · rw [Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr (varietyIntegralRationalizationIso X.variety k).injective
  · exact Submodule.comap_top (varietyIntegralRationalizationIso X.variety k).toLinearMap

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
