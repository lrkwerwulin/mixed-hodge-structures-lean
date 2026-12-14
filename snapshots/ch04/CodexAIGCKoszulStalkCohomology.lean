import CodexAIGCKoszulTopStalkCohomology
import CodexAIGCKoszulBottomStalkCohomology
import CodexAIGCKoszulInteriorStalkCohomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace CodexAIGC.KoszulStalkCohomology

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

set_option maxHeartbeats 550000 in
theorem formula {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (hq : q ≤ p) (x : X.space) :
    Nonempty (
      (moduleSheafStalk ℚ
        ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) q).obj
          (koszulComplex D p)) x) ≅
      rationalSymmetricExteriorModule
        (moduleSheafStalk ℚ (kernel (exponentialRationalSheaf D)) x)
        (moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x) (p-q) q) := by
  cases q with
  | zero =>
      cases p with
      | zero => exact KoszulBottomStalkCohomology.zero D x
      | succ a => exact KoszulBottomStalkCohomology.positive D a x
  | succ q =>
      by_cases h : p = q+1
      · subst p
        simpa only [Nat.succ_eq_add_one, Nat.sub_self] using KoszulTopStalkCohomology.top D q x
      · obtain ⟨a, rfl⟩ : ∃ a : ℕ, p = q+a+2 := ⟨p-(q+2), by omega⟩
        have ha : q+a+2-q.succ = a+1 := by omega
        rw [ha]
        exact KoszulInteriorStalkCohomology.interior D a q x

end CodexAIGC.KoszulStalkCohomology

#print axioms CodexAIGC.KoszulStalkCohomology.formula
