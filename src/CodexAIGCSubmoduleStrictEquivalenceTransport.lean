import Mathlib.LinearAlgebra.Span.Basic

/-! Prepared, unverified transport of a genuinely proved strict image
identity along actual linear equivalences. This generic lemma takes an
explicit strict map premise and does not introduce Hodge-structure fields. -/
noncomputable section
namespace CodexAIGC.MixedHodge.FiltrationTransport
variable {K V U V' U' : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup V'] [Module K V'] [AddCommGroup U'] [Module K U']

theorem strict_map_transport (e : V ≃ₗ[K] V') (t : U ≃ₗ[K] U')
    (f : V →ₗ[K] U) (g : V' →ₗ[K] U')
    (P : Submodule K V) (Q : Submodule K U)
    (P' : Submodule K V') (Q' : Submodule K U')
    (hP : P.map e.toLinearMap = P') (hQ : Q.map t.toLinearMap = Q')
    (hcomm : t.toLinearMap.comp f = g.comp e.toLinearMap)
    (hstrict : P.map f = Q ⊓ LinearMap.range f) :
    P'.map g = Q' ⊓ LinearMap.range g := by
  have hr : (LinearMap.range f).map t.toLinearMap = LinearMap.range g := by
    calc
      (LinearMap.range f).map t.toLinearMap =
          (⊤ : Submodule K V).map (t.toLinearMap.comp f) := by
        rw [← Submodule.map_top f]
        exact (Submodule.map_comp _ _ _).symm
      _ = (⊤ : Submodule K V).map (g.comp e.toLinearMap) := congrArg (Submodule.map · ⊤) hcomm
      _ = ((⊤ : Submodule K V).map e.toLinearMap).map g := Submodule.map_comp _ _ _
      _ = (⊤ : Submodule K V').map g := by
        rw [Submodule.map_top,LinearMap.range_eq_top_of_surjective _ e.surjective]
      _ = LinearMap.range g := Submodule.map_top _
  have hs := congrArg (fun S : Submodule K U => S.map t.toLinearMap) hstrict
  rw [Submodule.map_inf _ t.injective,hQ,hr] at hs
  calc
    P'.map g = (P.map e.toLinearMap).map g := congrArg (Submodule.map g) hP.symm
    _ = P.map (g.comp e.toLinearMap) := (Submodule.map_comp _ _ _).symm
    _ = P.map (t.toLinearMap.comp f) := congrArg (Submodule.map · P) hcomm.symm
    _ = (P.map f).map t.toLinearMap := Submodule.map_comp _ _ _
    _ = Q' ⊓ LinearMap.range g := hs

end CodexAIGC.MixedHodge.FiltrationTransport