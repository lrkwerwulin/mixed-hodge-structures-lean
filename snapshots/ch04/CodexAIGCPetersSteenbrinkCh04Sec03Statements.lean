import CodexAIGCLemma49IntegralStalkFreeProof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CodexAIGCPetersSteenbrinkCh04Sec03Characters
import CodexAIGCPetersSteenbrinkCh04Sec03Functoriality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CodexAIGCCanonicalGradedLowerBound

/-! Complete IV.3 import and the local exterior-algebra / period formulas
used to identify the integral and rational weight structures. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData

def exteriorPowerPresheaf (R : Type) [CommRing R] (T : TopCat)
    (A : ModuleSheaf R T) (m : ℕ) : TopCat.Presheaf (ModuleCat R) T where
  obj V := ModuleCat.of R (⋀[R]^m (A.obj.obj V))
  map u := ModuleCat.ofHom (exteriorPower.map m (A.obj.map u).hom)
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    simpa using exteriorPower.map_id (R := R) (M := A.obj.obj V) (n := m)
  map_comp := by
    intro U V W u v
    apply ModuleCat.hom_ext
    simpa using exteriorPower.map_comp m (A.obj.map u).hom (A.obj.map v).hom

def exteriorPowerSheaf (R : Type) [CommRing R] (T : TopCat)
    (A : ModuleSheaf R T) (m : ℕ) : ModuleSheaf R T :=
  (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj
    (exteriorPowerPresheaf R T A m)

theorem lemma_4_9_exterior_cohomology_sheaves {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    Nonempty (exteriorPowerSheaf ℚ X.space
      ((godementDirectImageConstant ℚ D).homology 1) m ≅
        (godementDirectImageConstant ℚ D).homology m) := by sorry

theorem lemma_4_9_integral_stalk_free {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (x : X.space) :
    Nonempty (((TopCat.Presheaf.stalkFunctor (ModuleCat IntegerCoefficients) x).obj
      ((godementDirectImageConstant IntegerCoefficients D).homology m).obj)
      ≃ₗ[IntegerCoefficients]
        (Fin ((activeComponents D x).card.choose m) → IntegerCoefficients)) := by
  exact CodexAIGC.Lemma49IntegralStalkFreeProof.integralStalkFree D m x

def positiveNormalCircle (t : ℝ) : ℂ :=
  Complex.exp (TateComplexLattice.periodBase * (t : ℂ))

/-- The explicit positive normal-loop period underlying the lattice in Lemma 4.9(2). -/
theorem lemma_4_9_normal_loop_period :
    (∫ t in (0 : ℝ)..1, (positiveNormalCircle t)⁻¹ * deriv positiveNormalCircle t) =
      TateComplexLattice.periodBase := by
  have hd (t : ℝ) : deriv positiveNormalCircle t =
      positiveNormalCircle t * TateComplexLattice.periodBase := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) t := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa only [positiveNormalCircle,mul_one] using!
      ((ht.const_mul TateComplexLattice.periodBase).cexp).deriv
  have hi (t : ℝ) : (positiveNormalCircle t)⁻¹ * deriv positiveNormalCircle t =
      TateComplexLattice.periodBase := by
    have hn : positiveNormalCircle t ≠ 0 := Complex.exp_ne_zero _
    rw [hd,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  simp_rw [hi]
  simp


theorem rationalWeightEOne_negative_residue_degree {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (k : ℤ) (hk : k < m) :
    Subsingleton ((rationalWeightComplex D).weighted.SpectralPage 1 m k) := by
  let C := canonicalFiltered (godementDirectImagePlus ℚ D)
  letI : C.complex.IsStrictlyGE 0 := godementDirectImage_nonnegative ℚ D
  let e : ModuleCat.of ℚ ((rationalWeightComplex D).weighted.SpectralPage 1 m k) ≅
      hypercohomology ℚ X.space (weightedGradedPlus C m) k :=
    (rationalWeightComplex D).weighted.eOneComplexHomologyIso m k ≪≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) k).mapIso
        (C.godementSectionsWeightGradedIso 0 m) ≪≫
      (NativeModuleSheaves.nativeGodementHypercohomologyComputedIso ℚ X.space
        (weightedGradedPlus C m) k).symm
  have hz := CodexAIGC.CanonicalGradedLowerBound.hypercohomology_isZero ℚ X.space
    (godementDirectImagePlus ℚ D) m k hk
  exact ModuleCat.subsingleton_of_isZero (hz.of_iso e)

/-- The previously constructed restriction interface is compatible with the
already existing native restriction functor on exactly the same filtered objects. -/
theorem restrictWeightedMap_agrees_native {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) {C E : BoundedFiltered S T} (g : C ⟶ E) :
    (CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor f).map g =
      (NativeSheafFilteredComplexData.restrictWeightedFunctor (X := T) f).map g := by
  apply WeightedMap.ext
  exact (Classical.choose_spec (exists_restrictWeightedMap f g)).1

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
