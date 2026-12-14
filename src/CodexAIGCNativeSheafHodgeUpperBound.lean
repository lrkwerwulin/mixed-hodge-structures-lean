import Mathlib.Data.Int.Interval
import CodexAIGCNativeSheafBoundedSubquotients
import Mathlib.Order.Bounds.Basic

/-! Prepared and unverified: degreewise finite Hodge filtration together
with bounded-below support yields an actual high Hodge subcomplex vanishing
through any fixed degree. No finite-dimensional terms or global common
filtration bound are used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits
variable {R : Type} [CommRing R] {X : TopCat}

theorem hodgeStep_eventually_isStrictlyGE
    (C : Complex R X) (F : Decreasing R X C) (N n : ℤ) [C.IsStrictlyGE N] :
    ∃ p : ℤ, ∀ q : ℤ, p ≤ q → (F.step q : Complex R X).IsStrictlyGE (n+1) := by
  classical
  choose t ht using F.degree_upper
  obtain ⟨p, hp⟩ := ((Set.finite_Icc N n).image t).bddAbove
  refine ⟨p, fun q hpq => ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  by_cases hiN : i < N
  · exact IsZero.of_mono ((F.step q).arrow.f i)
      (C.isZero_of_isStrictlyGE N i hiN)
  · have hti : t i ≤ q := le_trans
      (hp ⟨i, ⟨by omega, by omega⟩, rfl⟩) hpq
    exact IsZero.of_mono
      ((Subobject.ofLE (F.step q) (F.step (t i)) (F.antitone hti)).f i) (ht i)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData