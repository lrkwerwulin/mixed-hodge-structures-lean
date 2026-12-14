import CodexAIGCGraphHarmonicCohomology

/-! Prepared/unverified. The closedness of weak boundaries is derived from
compact resolvent solvability and actual adjointness. No closed-range premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
namespace CodexAIGC.MixedHodge.GraphHilbertComplex.Data
open CodexAIGC.MixedHodge.CompactResolvent
variable {X Y Z E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable (C : Data X Y Z E F G)

def ambientHarmonics : Submodule ℝ E :=
  (LinearMap.ker C.laplacian.toLinearMap).map C.inclusion.toLinearMap

variable [CompleteSpace E]

lemma incoming_range_eq_weakCycles_inf_harmonicComplement (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    LinearMap.range C.incomingDifferential.toLinearMap =
      C.weakCycles ⊓ C.ambientHarmonicsᗮ := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    refine ⟨(C.mem_weakCycles_iff _).mpr (fun u => C.weak_chain u v), ?_⟩
    change C.incomingDifferential v ∈ (C.ambientHarmonics)ᗮ
    apply (C.ambientHarmonics.mem_orthogonal _).mpr
    rintro u ⟨h, hh, rfl⟩
    change inner ℝ (C.inclusion h) (C.incomingDifferential v) = 0
    exact (real_inner_comm (C.incomingDifferential v) (C.inclusion h)).trans
      (C.harmonic_boundary_orthogonal h hh v)
  · intro y hy
    obtain ⟨h, hh, v, hv⟩ := C.weakclosed_exists_harmonic_representative A hA hc y
      ((C.mem_weakCycles_iff y).mp hy.1)
    have he : inner ℝ (C.inclusion h) y = 0 :=
      (C.ambientHarmonics.mem_orthogonal y).mp hy.2 _ ⟨h, hh, rfl⟩
    have hb : inner ℝ (C.inclusion h) (C.incomingDifferential v) = 0 :=
      (real_inner_comm (C.incomingDifferential v) (C.inclusion h)).trans
        (C.harmonic_boundary_orthogonal h hh v)
    rw [hv, inner_add_right, hb, add_zero] at he
    have hjh : C.inclusion h = 0 := inner_self_eq_zero.mp he
    refine ⟨v, ?_⟩
    change C.incomingDifferential v = y
    simpa only [hjh, zero_add] using hv.symm

lemma incoming_range_isClosed (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    IsClosed (LinearMap.range C.incomingDifferential.toLinearMap : Set E) := by
  rw [C.incoming_range_eq_weakCycles_inf_harmonicComplement A hA hc]
  exact (LinearMap.range C.nextAdjoint.toLinearMap).isClosed_orthogonal.inter
    C.ambientHarmonics.isClosed_orthogonal

lemma weakBoundaries_isClosed (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    IsClosed (C.weakBoundaries : Set C.weakCycles) := by
  have he : (C.weakBoundaries : Set C.weakCycles) =
      Subtype.val ⁻¹' (LinearMap.range C.incomingDifferential.toLinearMap : Set E) := by
    ext y
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, congrArg Subtype.val hv⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, Subtype.ext hv⟩
  rw [he]
  exact (C.incoming_range_isClosed A hA hc).preimage continuous_subtype_val

end CodexAIGC.MixedHodge.GraphHilbertComplex.Data

