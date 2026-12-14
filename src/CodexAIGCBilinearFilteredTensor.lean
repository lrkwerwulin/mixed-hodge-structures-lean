import CodexAIGCTensorSubspaceImages
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Orthogonality of an actual bilinear form forces its tensor linearization
to preserve the concentrated target filtration. No tensor compatibility is
assumed as an additional input. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem bilinear_tensorSubspace_le_ker (B : LinearMap.BilinForm K V)
    (P Q : Submodule K V) (h : ∀ x ∈ P, ∀ y ∈ Q, B x y = 0) :
    tensorSubspace P Q ≤ LinearMap.ker (TensorProduct.lift B) := by
  rintro z ⟨t, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      change B (x : V) (y : V) = 0
      exact h x x.property y y.property
  | add x y hx hy =>
      simpa only [map_add] using (LinearMap.ker (TensorProduct.lift B)).add_mem hx hy

theorem bilinear_convolution_le_ker (B : LinearMap.BilinForm K V)
    (F : DecreasingFiltration K V) (k p : ℤ) (hp : k < p)
    (ho : ∀ a, F.step (k-a+1) ≤ (F.step a).orthogonalBilin B) :
    (F.tensorConvolution F).step p ≤ LinearMap.ker (TensorProduct.lift B) := by
  change (⨆ a : ℤ, tensorSubspace (F.step a) (F.step (p-a))) ≤ _
  refine iSup_le fun a => bilinear_tensorSubspace_le_ker B _ _ ?_
  intro x hx y hy
  exact ho a (F.antitone (by omega) hy) x hx

theorem bilinear_convolution_preserves (B : LinearMap.BilinForm K V)
    (F : DecreasingFiltration K V) (k : ℤ)
    (ho : ∀ a, F.step (k-a+1) ≤ (F.step a).orthogonalBilin B) :
    (F.tensorConvolution F).Preserves (DecreasingFiltration.concentrated k)
      (TensorProduct.lift B) := by
  intro p
  by_cases hp : p ≤ k
  · simp [DecreasingFiltration.concentrated, hp]
  · have hk : k < p := by omega
    rw [DecreasingFiltration.concentrated_step, if_neg hp]
    rintro y ⟨x, hx, rfl⟩
    exact bilinear_convolution_le_ker B F k p hk ho hx

end CodexAIGC.MixedHodge
