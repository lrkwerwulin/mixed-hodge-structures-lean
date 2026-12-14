import CodexAIGCAffineVertexConeBoundary

/-! The actual native cone acts as a primitive on genuine cycles. The
zero-degree assertion retains the augmentation condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace CodexAIGC.MixedHodge.AffineVertexChains
variable (R : Type) [Ring R] {E : Type} (a : E)

lemma tupleConeLinear_on_cycle {A : ModuleCat R} (n : ℕ)
    (z : A ⟶ (tupleChain R (E := E)).X (n+1))
    (hz : z ≫ (tupleChain R (E := E)).d (n+1) n = 0) :
    z ≫ tupleConeLinear R a (n+1) ≫ (tupleChain R (E := E)).d (n+2) (n+1) = z := by
  have h : z ≫ tupleConeLinear R a (n+1) ≫ (tupleChain R (E := E)).d (n+2) (n+1) +
      z ≫ (tupleChain R (E := E)).d (n+1) n ≫ tupleConeLinear R a n = z := by
    simpa only [Preadditive.comp_add,Category.assoc,Category.comp_id] using
      congrArg (fun f => z ≫ f) (tupleConeLinear_boundary R a n)
  rw [← Category.assoc z ((tupleChain R (E := E)).d (n+1) n) _,hz,
    Limits.zero_comp,add_zero] at h
  exact h

lemma tupleConeLinear_on_augmented_cycle {A : ModuleCat R}
    (z : A ⟶ (tupleChain R (E := E)).X 0)
    (hz : z ≫ tupleAugmentation R (E := E) = 0) :
    z ≫ tupleConeLinear R a 0 ≫ (tupleChain R (E := E)).d 1 0 = z := by
  have h : z ≫ tupleConeLinear R a 0 ≫ (tupleChain R (E := E)).d 1 0 +
      z ≫ tupleAugmentation R (E := E) ≫ tupleAugmentationSection R a = z := by
    simpa only [Preadditive.comp_add,Category.assoc,Category.comp_id] using
      congrArg (fun f => z ≫ f) (tupleConeLinear_boundary_zero R a)
  rw [← Category.assoc z (tupleAugmentation R (E := E)) _,hz,
    Limits.zero_comp,add_zero] at h
  exact h

end CodexAIGC.MixedHodge.AffineVertexChains
