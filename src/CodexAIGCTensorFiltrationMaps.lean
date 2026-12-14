import CodexAIGCFiniteFamilyFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {K V U V' U' : Type*} [Field K]
 [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
 [AddCommGroup V'] [Module K V'] [AddCommGroup U'] [Module K U']

/-- Actual tensor images preserve subspaces under maps preserving their factors. -/
theorem tensorSubspace_map_preserves (P : Submodule K V) (Q : Submodule K U)
    (P' : Submodule K V') (Q' : Submodule K U') (f : V →ₗ[K] V') (g : U →ₗ[K] U')
    (hf : P.map f ≤ P') (hg : Q.map g ≤ Q') :
    (tensorSubspace P Q).map (TensorProduct.map f g) ≤ tensorSubspace P' Q' := by
  rintro z ⟨x,⟨t,rfl⟩,rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => simp [tensorSubspace]
  | tmul x y =>
    refine ⟨(⟨f x,hf ⟨x,x.property,rfl⟩⟩ : P') ⊗ₜ[K]
      (⟨g y,hg ⟨y,y.property,rfl⟩⟩ : Q'),?_⟩
    simp [TensorProduct.mapIncl]
  | add x y hx hy =>
    simpa only [map_add] using Submodule.add_mem (tensorSubspace P' Q') hx hy

/-- Maps of increasing filtrations preserve the genuine tensor convolution. -/
theorem increasing_tensorConvolution_preserves
    (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (W' : IncreasingFiltration K V') (Z' : IncreasingFiltration K U')
    (f : V →ₗ[K] V') (g : U →ₗ[K] U')
    (hf : ∀ a, (W.step a).map f ≤ W'.step a)
    (hg : ∀ a, (Z.step a).map g ≤ Z'.step a) (n : ℤ) :
    ((W.tensorConvolution Z).step n).map (TensorProduct.map f g) ≤ (W'.tensorConvolution Z').step n := by
  change (⨆ i : ℤ, tensorSubspace (W.step i) (Z.step (n-i))).map _ ≤ _
  rw [Submodule.map_iSup]
  refine iSup_le fun i => ?_
  exact (tensorSubspace_map_preserves _ _ _ _ f g (hf i) (hg (n-i))).trans
    (le_iSup (fun i : ℤ => tensorSubspace (W'.step i) (Z'.step (n-i))) i)

/-- Maps of decreasing filtrations preserve the genuine tensor convolution. -/
theorem decreasing_tensorConvolution_preserves
    (F : DecreasingFiltration K V) (G : DecreasingFiltration K U)
    (F' : DecreasingFiltration K V') (G' : DecreasingFiltration K U')
    (f : V →ₗ[K] V') (g : U →ₗ[K] U')
    (hf : ∀ p, (F.step p).map f ≤ F'.step p)
    (hg : ∀ p, (G.step p).map g ≤ G'.step p) (n : ℤ) :
    ((F.tensorConvolution G).step n).map (TensorProduct.map f g) ≤ (F'.tensorConvolution G').step n := by
  change (⨆ i : ℤ, tensorSubspace (F.step i) (G.step (n-i))).map _ ≤ _
  rw [Submodule.map_iSup]
  refine iSup_le fun i => ?_
  exact (tensorSubspace_map_preserves _ _ _ _ f g (hf i) (hg (n-i))).trans
    (le_iSup (fun i : ℤ => tensorSubspace (F'.step i) (G'.step (n-i))) i)
end CodexAIGC.MixedHodge
