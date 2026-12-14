import CodexAIGCSubmoduleStrictEquivalenceTransport

/-! Preservation transported through actual linear-equivalence squares. -/
namespace CodexAIGC.MixedHodge
variable {K A B C D : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]

theorem submodule_preserves_of_equiv_square
    (f : A →ₗ[K] B) (g : C →ₗ[K] D) (e : A ≃ₗ[K] C) (d : B ≃ₗ[K] D)
    (P : Submodule K A) (Q : Submodule K B)
    (P' : Submodule K C) (Q' : Submodule K D)
    (hP : P.map e.toLinearMap = P') (hQ : Q.map d.toLinearMap = Q')
    (hcomm : d.toLinearMap.comp f = g.comp e.toLinearMap)
    (hpres : P'.map g ≤ Q') : P.map f ≤ Q := by
  rintro y ⟨x,hx,rfl⟩
  have he : e x ∈ P' := by rw [← hP]; exact ⟨x,hx,rfl⟩
  have hg : g (e x) ∈ Q' := hpres ⟨e x,he,rfl⟩
  have hc := LinearMap.congr_fun hcomm x
  have hd : d (f x) ∈ Q.map d.toLinearMap := by
    rw [hQ]
    exact (congrArg (fun z => z ∈ Q') hc).mpr hg
  obtain ⟨z,hz,hze⟩ := hd
  have hzEq := d.injective hze
  rw [hzEq] at hz
  exact hz

end CodexAIGC.MixedHodge
