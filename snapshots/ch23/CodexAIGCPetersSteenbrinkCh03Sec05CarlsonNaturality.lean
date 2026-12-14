import CodexAIGCPetersSteenbrinkCh03Sec05CarlsonStatements
import CodexAIGCPetersSteenbrinkCh03Sec05ExamplesStatements

/-! The naturality and period-quotient clauses of 3.31 and 3.34.
Every quotient map below is induced by actual pre/postcomposition.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05.CarlsonNaturality
open CategoryTheory
universe u
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]

def weightHomPush {A B B' : MHSCat.{u} R} (f : B ⟶ B') :
    weightHom R A B →+ weightHom R A B' where
  toFun φ := ⟨(f.linear.baseChange ℂ).comp φ.val, by sorry⟩
  map_zero' := by sorry
  map_add' := by sorry

def weightHomPull {A A' B : MHSCat.{u} R} (f : A' ⟶ A) :
    weightHom R A B →+ weightHom R A' B where
  toFun φ := ⟨φ.val.comp (f.linear.baseChange ℂ), by sorry⟩
  map_zero' := by sorry
  map_add' := by sorry

theorem carlsonDenominator_push {A B B' : MHSCat.{u} R} (f : B ⟶ B') :
    carlsonDenominator R A B ≤
      (carlsonDenominator R A B').comap (weightHomPush R f) := by
  sorry

theorem carlsonDenominator_pull {A A' B : MHSCat.{u} R} (f : A' ⟶ A) :
    carlsonDenominator R A B ≤
      (carlsonDenominator R A' B).comap (weightHomPull R f) := by
  sorry

def quotientPush {A B B' : MHSCat.{u} R} (f : B ⟶ B') :
    CarlsonQuotient R A B →+ CarlsonQuotient R A B' :=
  QuotientAddGroup.map _ _ (weightHomPush R f) (carlsonDenominator_push R f)

def quotientPull {A A' B : MHSCat.{u} R} (f : A' ⟶ A) :
    CarlsonQuotient R A B →+ CarlsonQuotient R A' B :=
  QuotientAddGroup.map _ _ (weightHomPull R f) (carlsonDenominator_pull R f)

def extensionPush {A B B' : MHSCat.{u} R} (f : B ⟶ B') :
    weightSplitExtOne R A B →+ weightSplitExtOne R A B' where
  toFun x := ⟨x.val.comp (Abelian.Ext.mk₀ f) (by omega : 1+0=1), by sorry⟩
  map_zero' := by sorry
  map_add' := by sorry

def extensionPull {A A' B : MHSCat.{u} R} (f : A' ⟶ A) :
    weightSplitExtOne R A B →+ weightSplitExtOne R A' B where
  toFun x := ⟨(Abelian.Ext.mk₀ f).comp x.val (by omega : 0+1=1), by sorry⟩
  map_zero' := by sorry
  map_add' := by sorry

/-- The same normalized isomorphisms are natural in both endpoints.
The Ext arrows are the actual derived Ext push/pull maps, and the
quotient arrows are induced by actual complex-linear composition. -/
structure NaturalWeightSplitClassifier where
  equiv : ∀ (A B : MHSCat.{u} R) [Module.Free R A.carrier] [Module.Free R B.carrier],
    weightSplitExtOne R A B ≃+ CarlsonQuotient R A B
  normalized : ∀ (A B : MHSCat.{u} R) [Module.Free R A.carrier] [Module.Free R B.carrier]
    (E : Extension R A B) (S : CarlsonSections E),
    ∃ φ : weightHom R A B,
      (E.i.linear.baseChange ℂ).comp φ.val = S.complex - S.integral.baseChange ℂ ∧
      equiv A B (weightSplitExtensionClass R E S) = QuotientAddGroup.mk' (carlsonDenominator R A B) φ
  push : ∀ (A B B' : MHSCat.{u} R) [Module.Free R A.carrier]
    [Module.Free R B.carrier] [Module.Free R B'.carrier] (f : B ⟶ B')
    (x : weightSplitExtOne R A B),
    equiv A B' (extensionPush R f x) = quotientPush R f (equiv A B x)
  pull : ∀ (A A' B : MHSCat.{u} R) [Module.Free R A.carrier]
    [Module.Free R A'.carrier] [Module.Free R B.carrier] (f : A' ⟶ A)
    (x : weightSplitExtOne R A B),
    equiv A' B (extensionPull R f x) = quotientPull R f (equiv A B x)

theorem theorem_3_31_1_natural (hR : IntegralCoeff R) :
    Nonempty (NaturalWeightSplitClassifier.{u} R) := by
  sorry

/-- The exponential description in 3.34(1). The character is fixed
on every representative of C/(2πi)^k Z, not an unspecified isomorphism. -/
theorem periodQuotient_complexMultiplicative (k : ℤ) :
    ∃! e : Multiplicative (PeriodQuotient k) ≃* ℂˣ,
      (∀ z : ℂ,
        (e (Multiplicative.ofAdd (QuotientAddGroup.mk' (periodLattice k) z)) : ℂ) =
          Complex.exp ((2 * (Real.pi : ℂ) * Complex.I / twoPiIPeriod k) * z)) ∧
      Continuous e ∧ Continuous e.symm := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05.CarlsonNaturality
