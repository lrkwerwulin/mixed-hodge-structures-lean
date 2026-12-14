import CodexAIGCRingContinuousOpenCochains
import CodexAIGCSmallContinuousSingularChains

/-! The simplicial maps for a binary open cover. A small simplex is in the
image of one of the two open inclusions. The common representatives come
from the actual intersection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.RingContinuousSingular

open ContinuousSingular

variable {M : Type} [TopologicalSpace M]

def binaryOpens (U V : Opens M) : Bool → Opens M
  | false => U
  | true => V

/-- The inclusion of simplices in an open of a cover factors through the
simplices subordinate to the cover. -/
def openIntoSmall {J : Type} (W : J → Opens M) (j : J) :
    continuousNativeSet (W j) ⟶ smallContinuousSingularSet W where
  app a := ↾fun σ =>
    ⟨(openContinuousSingularMap (Subtype.val : W j → M) continuous_subtype_val).app a σ,
      ⟨j, fun x => (TopCat.toSSetObjEquiv (TopCat.of (W j)) a σ x).property⟩⟩
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((openContinuousSingularMap (Subtype.val : W j → M)
        continuous_subtype_val).naturality f) σ

theorem openIntoSmall_inclusion {J : Type} (W : J → Opens M) (j : J) :
    openIntoSmall W j ≫ smallContinuousSingularInclusion W =
      openContinuousSingularMap (Subtype.val : W j → M) continuous_subtype_val :=
  rfl

/-- Every small simplex lifts to one of the opens of the given cover. -/
theorem openIntoSmall_jointly_surjective {J : Type} (W : J → Opens M) (n : ℕ)
    (σ : (smallContinuousSingularSet W).obj (op (SimplexCategory.mk n))) :
    ∃ (j : J) (τ : (continuousNativeSet (W j)).obj (op (SimplexCategory.mk n))),
      (openIntoSmall W j).app _ τ = σ := by
  obtain ⟨j, hj⟩ := σ.property
  exact ⟨j, continuousSimplexOpenLift (W j) σ.val hj,
    Subtype.ext (continuousSimplexOpenLift_inclusion (W j) σ.val hj)⟩

def inclusionBetweenOpens {U V : Opens M} (h : U ≤ V) :
    continuousNativeSet U ⟶ continuousNativeSet V :=
  openContinuousSingularMap (Set.inclusion h) (continuous_inclusion h)

/-- Two open simplices that agree as small simplices come from the same
simplex in the actual intersection. -/
theorem binary_common_lift (U V : Opens M) (n : ℕ)
    (u : (continuousNativeSet U).obj (op (SimplexCategory.mk n)))
    (v : (continuousNativeSet V).obj (op (SimplexCategory.mk n)))
    (huv : (openIntoSmall (binaryOpens U V) false).app _ u =
      (openIntoSmall (binaryOpens U V) true).app _ v) :
    ∃ z : (continuousNativeSet (U ⊓ V : Opens M)).obj (op (SimplexCategory.mk n)),
      (inclusionBetweenOpens (show U ⊓ V ≤ U from inf_le_left)).app _ z = u ∧
      (inclusionBetweenOpens (show U ⊓ V ≤ V from inf_le_right)).app _ z = v := by
  let a := op (SimplexCategory.mk n)
  let σ : (continuousNativeSet M).obj a :=
    (openContinuousSingularMap (Subtype.val : U → M) continuous_subtype_val).app a u
  have hσ :
      σ = (openContinuousSingularMap (Subtype.val : V → M) continuous_subtype_val).app a v :=
    congrArg Subtype.val huv
  have h : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M) a σ x ∈ (U ⊓ V : Opens M) := by
    intro x
    constructor
    · exact (TopCat.toSSetObjEquiv (TopCat.of U) a u x).property
    · rw [hσ]
      exact (TopCat.toSSetObjEquiv (TopCat.of V) a v x).property
  let z := continuousSimplexOpenLift (U ⊓ V : Opens M) σ h
  have hz :
      (openContinuousSingularMap (Subtype.val : (U ⊓ V : Opens M) → M)
        continuous_subtype_val).app a z = σ :=
    continuousSimplexOpenLift_inclusion (U ⊓ V : Opens M) σ h
  refine ⟨z, ?_, ?_⟩
  · apply continuousOpenInclusion_injective U n
    exact hz
  · apply continuousOpenInclusion_injective V n
    exact hz.trans hσ

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.openIntoSmall_inclusion
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.openIntoSmall_jointly_surjective
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binary_common_lift
