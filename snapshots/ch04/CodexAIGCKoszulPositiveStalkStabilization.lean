import CodexAIGCAdjacentHomologyMap
import CodexAIGCKoszulTopStalkStabilization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace CodexAIGC.KoszulPositiveStalkStabilization

open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev point (x : X.space) :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℚ) X.space ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x

private theorem point_additive (x : X.space) : (point (X := X) x).Additive := by
  dsimp only [point]
  infer_instance

attribute [local instance] point_additive

private abbrev complex (p : ℕ) (x : X.space) :=
  ((point (X := X) x).mapHomologicalComplex (.up ℕ)).obj (koszulModel D p).complex

/-- The chosen natural finite transition after the actual sheaf stalk functor. -/
def transition (p : ℕ) (x : X.space) : complex D p x ⟶ complex D (p+1) x :=
  ((point (X := X) x).mapHomologicalComplex (.up ℕ)).map
    (Classical.choose (exists_koszulTransitionNat D p))

/-- All positive degrees at most the finite stage stabilize under its
actual homology map, including the separate finite-top boundary. -/
theorem homology_isIso (p q : ℕ) (hq₀ : 0 < q) (hq : q ≤ p) (x : X.space) :
    IsIso (HomologicalComplex.homologyMap (transition D p x) q) := by
  cases q with
  | zero => omega
  | succ n =>
      apply AdjacentHomologyMap.isIso_of_adjacent (transition D p x)
        n (n+1) (n+2) (by simp) (by simp [Nat.add_assoc])
      have he :
          (HomologicalComplex.shortComplexFunctor' (ModuleCat ℚ) (.up ℕ) n (n+1) (n+2)).map
              (transition D p x) =
            KoszulInteriorStalkStabilization.transition D p n x := by
        apply ShortComplex.hom_ext <;> rfl
      rw [he]
      by_cases hp : p = n+1
      · subst p
        exact KoszulTopStalkStabilization.homology_isIso D n x
      · let a := p-(n+2)
        have hpa : p = n+a+2 := by dsimp [a]; omega
        exact KoszulInteriorStalkStabilization.homology_isIso D p a n hpa x

end CodexAIGC.KoszulPositiveStalkStabilization

#print axioms CodexAIGC.KoszulPositiveStalkStabilization.transition
#print axioms CodexAIGC.KoszulPositiveStalkStabilization.homology_isIso
