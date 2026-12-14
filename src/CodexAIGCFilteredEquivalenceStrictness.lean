import CodexAIGCNativeTateGradedFilteredMaps
import CodexAIGCFilteredCochainSplitting

/-! Prepared: strictness transported through actual linear and filtered chain
isomorphisms. The square and subspace images are mathematical input data;
strictness of the transported differential is proved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory

namespace FilteredEquivalenceTransport
variable {K A B A' B' : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']

theorem strict_of_equiv (f : A →ₗ[K] B) (g : A' →ₗ[K] B')
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (P : Submodule K A) (Q : Submodule K B)
    (P' : Submodule K A') (Q' : Submodule K B')
    (hP : P.map eA.toLinearMap = P') (hQ : Q.map eB.toLinearMap = Q')
    (hs : ∀ x, eB (f x) = g (eA x))
    (hg : CodexAIGC.FilteredLinearMap.Strict g P' Q') :
    CodexAIGC.FilteredLinearMap.Strict f P Q := by
  apply (CodexAIGC.FilteredLinearMap.strict_iff_preserves_and_lift f P Q).mpr
  constructor
  · intro x hx
    have hx' : eA x ∈ P' := hP ▸ ⟨x,hx,rfl⟩
    have hy' := hg.preserves hx'
    rw [← hs x, ← hQ] at hy'
    obtain ⟨y,hy,he⟩ := hy'
    exact eB.injective he ▸ hy
  · intro y hy hyQ
    obtain ⟨x,hx⟩ := hy
    have hy' : eB y ∈ LinearMap.range g := ⟨eA x, by rw [← hs x,hx]⟩
    have hyQ' : eB y ∈ Q' := hQ ▸ ⟨y,hyQ,rfl⟩
    obtain ⟨x',hx',he⟩ := hg.lift hy' hyQ'
    have hxi : eA.symm x' ∈ P := by
      rw [← hP] at hx'
      obtain ⟨z,hz,hz'⟩ := hx'
      have hzEq : eA.symm x' = z := by
        apply eA.injective
        rw [eA.apply_symm_apply]
        exact hz'.symm
      exact hzEq ▸ hz
    refine ⟨eA.symm x',hxi,eB.injective ?_⟩
    rw [hs,eA.apply_symm_apply,he]

end FilteredEquivalenceTransport
end CodexAIGC.MixedHodge
