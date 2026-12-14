import CodexAIGCKoszulDiagonalCycleNormalization
import CodexAIGCAdjacentHomologyMap
import Mathlib.Algebra.Homology.QuasiIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.KoszulDiagonalTopQuasiIso

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  KoszulTopComplexCycle KoszulTopSectionNormalization LogWeightPresheafComplex

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- For the same actual finite comparison, the defining pure-section
formula gives the actual top projected homology isomorphism. -/
theorem isIso (m : ℕ)
    (f : sourceComplex D (m+1) ⟶
      (logWeightSubcomplex D ((m+1 : ℕ) : ℤ) : CochainComplex (ModuleSheaf ℂ X.space) ℤ))
    (hf : PureFormula D (m+1) f) :
    IsIso (homologyMap (f ≫ (logWeight D).gradedProjection ((m+1 : ℕ) : ℤ))
      ((m+1 : ℕ) : ℤ)) := by
  let h₀ : ClosedUnderDerivative D (m : ℤ) := fun V p a ha =>
    CodexLogWeightDifferentialClosure.membership D V p (m : ℤ) ha
  let h₁ : ClosedUnderDerivative D ((m+1 : ℕ) : ℤ) := fun V p a ha =>
    CodexLogWeightDifferentialClosure.membership D V p ((m+1 : ℕ) : ℤ) ha
  let hW : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
      LogWeightMembership D V p (m : ℤ) a →
        LogWeightMembership D V p ((m+1 : ℕ) : ℤ) a := fun V p a ha =>
    CodexLogWeightOrderProof.membership_mono D V p (show (m : ℤ) ≤ ((m+1 : ℕ) : ℤ) by omega) ha
  let g := f ≫ (logWeight D).gradedProjection ((m+1 : ℕ) : ℤ)
  apply SheafStalkHomologyReflection.isIso_of_stalks g ((m+1 : ℕ) : ℤ)
  intro x
  let c := Classical.choice (D.adapted x)
  let V : Opens X.space := ⟨c.chart.val.source,c.chart.val.open_source⟩
  have hx : x ∈ V := c.contains
  have hV : (V : Set X.space) ⊆ c.chart.val.source := Set.Subset.rfl
  let P := SheafFilteredQuasiIsoDetection.stalk ℂ X.space x
  let H := P.mapHomologicalComplex (.up ℤ)
  have hb := KoszulDiagonalCycleNormalization.homologyMap_bijective
    D m h₀ h₁ hW x c V hx hV f hf
  have hs : IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat ℂ) (.up ℤ)
        (((m+1 : ℕ) : ℤ)-1) ((m+1 : ℕ) : ℤ) (((m+1 : ℕ) : ℤ)+1)).map (H.map g))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  exact AdjacentHomologyMap.isIso_of_adjacent (H.map g)
    (((m+1 : ℕ) : ℤ)-1) ((m+1 : ℕ) : ℤ) (((m+1 : ℕ) : ℤ)+1)
    (CochainComplex.prev ℤ ((m+1 : ℕ) : ℤ))
    (CochainComplex.next ℤ ((m+1 : ℕ) : ℤ)) hs

theorem quasiIsoAt (m : ℕ)
    (f : sourceComplex D (m+1) ⟶
      (logWeightSubcomplex D ((m+1 : ℕ) : ℤ) : CochainComplex (ModuleSheaf ℂ X.space) ℤ))
    (hf : PureFormula D (m+1) f) :
    QuasiIsoAt (f ≫ (logWeight D).gradedProjection ((m+1 : ℕ) : ℤ))
      ((m+1 : ℕ) : ℤ) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).2 (isIso D m f hf)

end CodexAIGC.KoszulDiagonalTopQuasiIso

#print axioms CodexAIGC.KoszulDiagonalTopQuasiIso.isIso
#print axioms CodexAIGC.KoszulDiagonalTopQuasiIso.quasiIsoAt
