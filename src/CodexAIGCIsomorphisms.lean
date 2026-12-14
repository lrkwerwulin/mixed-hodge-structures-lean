import CodexAIGCMixedStrictness
import CodexAIGCHodgeCategories

/-! A bijective rational mixed Hodge morphism is an actual Hodge isomorphism (3.7). -/
noncomputable section

namespace CodexAIGC.MixedHodge

section LinearInverse
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

theorem strict_inverse_preserves (e : M ≃ₗ[K] N) (P : Submodule K M) (Q : Submodule K N)
    (h : CodexAIGC.FilteredLinearMap.Strict e.toLinearMap P Q) :
    Q.map e.symm.toLinearMap ≤ P := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨z, hz, he⟩ := h.lift ⟨e.symm y, e.apply_symm_apply y⟩ hy
  change e z = y at he
  rw [← he]
  simpa using hz

end LinearInverse

namespace MixedHodgeMorphism

variable {V V' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  {H : MixedHodgeStructure V} {H' : MixedHodgeStructure V'}

/-- The rational inverse preserves both filtrations by proved strictness. -/
def inverse (f : MixedHodgeMorphism H H') (hf : Function.Bijective f.linear) :
    MixedHodgeMorphism H' H where
  linear := (LinearEquiv.ofBijective f.linear hf).symm.toLinearMap
  weight_preserves := by
    intro n
    exact strict_inverse_preserves (LinearEquiv.ofBijective f.linear hf)
      (H.weight.step n) (H'.weight.step n) (f.strict_weight_step n)
  hodge_preserves := by
    intro p
    let e := (LinearEquiv.ofBijective f.linear hf).baseChange ℚ ℂ V V'
    exact strict_inverse_preserves e (H.hodge.step p) (H'.hodge.step p)
      (f.strict_hodge_step p)

@[simp] theorem inverse_comp (f : MixedHodgeMorphism H H') (hf : Function.Bijective f.linear) :
    comp (f.inverse hf) f = id H := by
  apply mixedHodgeMorphism_ext
  ext x
  exact (LinearEquiv.ofBijective f.linear hf).symm_apply_apply x

@[simp] theorem comp_inverse (f : MixedHodgeMorphism H H') (hf : Function.Bijective f.linear) :
    comp f (f.inverse hf) = id H' := by
  apply mixedHodgeMorphism_ext
  ext x
  exact (LinearEquiv.ofBijective f.linear hf).apply_symm_apply x

end MixedHodgeMorphism

namespace MixedHodgeCat
open CategoryTheory

def isoOfBijective {X Y : MixedHodgeCat} (f : X ⟶ Y) (hf : Function.Bijective f.linear) :
    X ≅ Y where
  hom := f
  inv := f.inverse hf
  hom_inv_id := f.inverse_comp hf
  inv_hom_id := f.comp_inverse hf

end MixedHodgeCat

end CodexAIGC.MixedHodge
