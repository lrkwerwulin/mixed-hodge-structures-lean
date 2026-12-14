import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
noncomputable section
namespace CodexAIGC.MixedHodge.BilinearOrthogonalTransport
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

/-- Orthogonal complements transport along an actual linear equivalence and
an explicitly proved form comparison. -/
theorem orthogonal_comap (e : V ≃ₗ[K] U) (Q : LinearMap.BilinForm K V)
    (Q' : LinearMap.BilinForm K U) (hQ : ∀ x y, Q x y = Q' (e x) (e y))
    (P : Submodule K U) :
    (P.comap e.toLinearMap).orthogonalBilin Q = (P.orthogonalBilin Q').comap e.toLinearMap := by
  ext x
  simp only [Submodule.mem_orthogonalBilin_iff,Submodule.mem_comap,LinearEquiv.coe_coe]
  constructor
  · intro h y hy
    obtain ⟨z,rfl⟩ := e.surjective y
    have hz := h z hy
    change Q z x = 0 at hz
    change Q' (e z) (e x) = 0
    rw [← hQ]
    exact hz
  · intro h y hy
    have hz := h (e y) hy
    change Q' (e y) (e x) = 0 at hz
    change Q y x = 0
    rw [hQ]
    exact hz
end CodexAIGC.MixedHodge.BilinearOrthogonalTransport