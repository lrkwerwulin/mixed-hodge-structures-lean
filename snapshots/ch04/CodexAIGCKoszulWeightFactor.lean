import CodexAIGCKoszulConstructionBase
import CodexAIGCCochainFactorization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulWeightFactor

open NativeModuleSheaves NativeSheafCoefficients
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

theorem term_full (p n : ℕ) (hn : n ≤ p) :
    IsIso (((logWeight D).step p).arrow.f (n : ℤ)) := by
  let A := (logWeight D).step n
  let B := (logWeight D).step p
  have h : A ≤ B := (logWeight D).monotone (by exact_mod_cast hn)
  let u := Subobject.ofLE A B h
  have he : u.f (n : ℤ) ≫ B.arrow.f (n : ℤ) = A.arrow.f (n : ℤ) :=
    congrArg (fun g => g.f (n : ℤ)) (Subobject.ofLE_arrow h)
  haveI : IsIso (A.arrow.f (n : ℤ)) := CodexLogWeightUpper63.degree_full D n
  haveI : Epi (B.arrow.f (n : ℤ)) := epi_of_epi_fac he
  haveI : Mono (B.arrow.f (n : ℤ)) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) (n : ℤ)).map B.arrow))
  exact isIso_of_mono_of_epi _

/-- The original scalar-extended bounded Koszul complex maps uniquely through the
original weight step in any comparison with the logarithmic complex. -/
theorem exists_factor (p : ℕ)
    (f : (extendComplex X.space (algebraMap ℚ ℂ)).obj (koszulComplex D p) ⟶ logarithmicDeRham D) :
    ∃! u : (extendComplex X.space (algebraMap ℚ ℂ)).obj (koszulComplex D p) ⟶
      ((logWeight D).step p : NativeSheafFilteredComplexData.Complex ℂ X.space),
      u ≫ ((logWeight D).step p).arrow = f := by
  apply CochainFactorization.exists_factor
  intro i
  let F := extend X.space (algebraMap ℚ ℂ)
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi with n hn
    subst i
    by_cases hp : n ≤ p
    · exact Or.inr (term_full D p n hp)
    · left
      change IsZero (F.obj ((koszulComplex D p).X (n : ℤ)))
      exact F.map_isZero (((koszulModel D p).above n (by omega)).of_iso
        ((koszulModel D p).complex.extendXIso ComplexShape.embeddingUpNat rfl))
  · left
    letI : (koszulComplex D p).IsStrictlyGE 0 :=
      inferInstanceAs (CochainComplex.IsStrictlyGE
        ((koszulModel D p).complex.extend ComplexShape.embeddingUpNat) 0)
    exact F.map_isZero ((koszulComplex D p).isZero_of_isStrictlyGE 0 i (by omega))

end CodexAIGC.KoszulWeightFactor

#print axioms CodexAIGC.KoszulWeightFactor.exists_factor