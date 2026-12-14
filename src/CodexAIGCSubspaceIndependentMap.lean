import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Transport independence when a linear map is injective on the common
containing subspace; ambient injectivity is unnecessary. -/
namespace CodexAIGC.MixedHodge
variable {K V U ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

theorem independent_map_on_subspace (A : ι → Submodule K V)
    (P : Submodule K V) (hAP : ∀ i, A i ≤ P) (hA : iSupIndep A)
    (f : V →ₗ[K] U)
    (hinj : ∀ x ∈ P, ∀ y ∈ P, f x = f y → x = y) :
    iSupIndep (fun i => (A i).map f) := by
  simp_rw [iSupIndep, disjoint_iff_inf_le] at hA ⊢
  rintro i _ ⟨⟨x, hxi, rfl⟩, hx⟩
  simp_rw [← Submodule.map_iSup] at hx
  obtain ⟨y, hy, he⟩ := hx
  have hyP : y ∈ P :=
    (iSup_le fun j => iSup_le fun _ => hAP j) hy
  have hyx : y = x := hinj y hyP x (hAP i hxi) he
  have hx0 : x = 0 := hA i ⟨hxi, by simpa only [hyx] using hy⟩
  simp [hx0]

end CodexAIGC.MixedHodge

