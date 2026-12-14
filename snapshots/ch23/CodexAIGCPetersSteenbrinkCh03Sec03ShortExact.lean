import CodexAIGCPetersSteenbrinkCh03Sec03EulerStatements
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import CodexAIGCGeneralMixedCohomologyFunctor
import CodexAIGCRationalizedMixedGrothendieckGroup

/-! Remark 3.17 and formula (III–9) on the actual filtered terms. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03

open CategoryTheory CategoryTheory.Limits Comparison
open NativeModuleSheaves NativeSheafFilteredComplexData

private def isShortExactPair {C : Type*} [Category C] [HasZeroMorphisms C]
    {A B D : C} (i : A ⟶ B) (p : B ⟶ D) : Prop :=
  ∃ h : i ≫ p = 0, (ShortComplex.mk i p h).ShortExact

private def restrictLinear {K : Type} [Field K] {A B : ModuleCat K}
    {P : Submodule K A} {Q : Submodule K B} (f : A ⟶ B)
    (h : P.map f.hom ≤ Q) : ModuleCat.of K P ⟶ ModuleCat.of K Q :=
  ModuleCat.ofHom ((f.hom.comp P.subtype).codRestrict Q (fun x => h ⟨x.val, x.property, rfl⟩))

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

private def ratStep {A B : GeneralCoefficientMixedHodgeComplex R} (f : A ⟶ B) (a n : ℤ) :=
  restrictLinear (f.rationalized.chainMap.f n) (f.rationalized.weight_preserves n a)

private def complexIntersectionStep {A B : GeneralCoefficientMixedHodgeComplex R}
    (f : A ⟶ B) (a p n : ℤ) :
    ModuleCat.of ℂ ↥((A.native.bifiltered.weight n).step a ⊓
      (A.native.bifiltered.filtration n).step p) ⟶
    ModuleCat.of ℂ ↥((B.native.bifiltered.weight n).step a ⊓
      (B.native.bifiltered.filtration n).step p) :=
  restrictLinear (f.native.chain.f n)
    (le_inf ((Submodule.map_mono inf_le_left).trans (f.native.weight_preserves n a))
      ((Submodule.map_mono inf_le_right).trans (f.native.filtration_preserves n p)))

/-- Exactness of the mixed complex sequence is imposed on the original
terms, the rational weight steps, and the complex intersection steps. -/
structure MixedComplexShortExact {A B D : GeneralCoefficientMixedHodgeComplex R} (i : A ⟶ B) (p : B ⟶ D) : Prop where
  source : ∀ n : ℤ, isShortExactPair (i.source.f n) (p.source.f n)
  weight : ∀ a n : ℤ, isShortExactPair (ratStep i a n) (ratStep p a n)
  intersection : ∀ a b n : ℤ,
    isShortExactPair (complexIntersectionStep i a b n) (complexIntersectionStep p a b n)

private def sheafNativeIntersection {X : TopCat} (C : BoundedBifiltered ℂ X) (a p : ℤ) :
    Subobject C.complex := C.weight.step a ⊓ C.hodge.step p

private def sheafIntersectionMap {X : TopCat} {A B : NativeGeneralSheafMixedHodgeComplex R X}
    (f : A ⟶ B) (a p : ℤ) :
    (sheafNativeIntersection A.native a p : Complex ℂ X) ⟶
      (sheafNativeIntersection B.native a p : Complex ℂ X) :=
  (sheafNativeIntersection B.native a p).factorThru
    ((sheafNativeIntersection A.native a p).arrow ≫ f.native.weighted.chainMap) (by sorry)

/-- The sheaf version imposes exactness as a sequence of sheaves on
each term and on the same filtered subcomplexes. -/
structure MixedSheafComplexShortExact {X : TopCat} {A B D : NativeGeneralSheafMixedHodgeComplex R X}
    (i : A ⟶ B) (p : B ⟶ D) : Prop where
  source : ∀ n : ℤ, isShortExactPair (i.source.hom.f n) (p.source.hom.f n)
  weight : ∀ a n : ℤ, isShortExactPair ((i.rationalized.weightMap a).f n) ((p.rationalized.weightMap a).f n)
  intersection : ∀ a b n : ℤ,
    isShortExactPair ((sheafIntersectionMap i a b).f n) ((sheafIntersectionMap p a b).f n)

def SupportsWeightCohomology (A : GeneralCoefficientMixedHodgeComplex R) (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ a n : ℤ, (a,n) ∉ S → Subsingleton ((A.rationalized.graded a).complex.homology n)

/-- Formula (III–9) in the actual pure-Hodge Grothendieck group. -/
theorem remark_3_17_euler {A B D : GeneralCoefficientMixedHodgeComplex R}
    {i : A ⟶ B} {p : B ⟶ D} (s : MixedComplexShortExact i p)
    (S : Finset (ℤ × ℤ)) (ha : SupportsWeightCohomology A S)
    (hb : SupportsWeightCohomology B S) (hd : SupportsWeightCohomology D S) :
    gradedHodgeEuler R B S = gradedHodgeEuler R A S + gradedHodgeEuler R D S := by
  sorry

/-- The alternating class in the Grothendieck group of the original
coefficient MHS category, before passing to its field-valued invariant. -/
def originalCoefficientEuler (A : GeneralCoefficientMixedHodgeComplex R) (S : Finset ℤ) :
    RationalizedMixedGrothendieckGroup R (CanonicalRationalization.Carrier R)
      (CanonicalRationalization.identification R) :=
  ∑ n ∈ S, (if Even n then (1 : ℤ) else -1) •
    RationalizedMixedGrothendieckGroup.objectClass R (CanonicalRationalization.Carrier R)
      (CanonicalRationalization.identification R)
      (GeneralCoefficientMixedHodgeComplex.cohomologyMixedObject R A n)

theorem remark_3_17_originalEuler {A B D : GeneralCoefficientMixedHodgeComplex R}
    {i : A ⟶ B} {p : B ⟶ D} (s : MixedComplexShortExact i p)
    (S : Finset ℤ)
    (ha : ∀ n ∉ S, Subsingleton (A.source.complex.homology n))
    (hb : ∀ n ∉ S, Subsingleton (B.source.complex.homology n))
    (hd : ∀ n ∉ S, Subsingleton (D.source.complex.homology n)) :
    originalCoefficientEuler B S = originalCoefficientEuler A S + originalCoefficientEuler D S := by
  sorry

/-- The sheaf assertion of 3.17 uses the actual Godement global
complexes and the same finite-support characteristic. -/
theorem remark_3_17_sheafEuler {X : TopCat} {A B D : NativeGeneralSheafMixedHodgeComplex R X}
    {i : A ⟶ B} {p : B ⟶ D} (s : MixedSheafComplexShortExact i p)
    (S : Finset (ℤ × ℤ))
    (ha : SupportsWeightCohomology (godementMixedHodgeComplex R X A) S)
    (hb : SupportsWeightCohomology (godementMixedHodgeComplex R X B) S)
    (hd : SupportsWeightCohomology (godementMixedHodgeComplex R X D) S) :
    gradedHodgeEuler R (godementMixedHodgeComplex R X B) S =
      gradedHodgeEuler R (godementMixedHodgeComplex R X A) S +
        gradedHodgeEuler R (godementMixedHodgeComplex R X D) S := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
