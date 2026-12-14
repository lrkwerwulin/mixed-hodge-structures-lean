import CodexAIGCGraphHarmonicRepresentatives

/-! Prepared/unverified. The actual weak Hilbert cohomology quotient:
weak cycles annihilate the range of the outgoing adjoint, and boundaries are
in the ambient Hilbert space. No smooth/de Rham comparison is claimed. -/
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

def weakCycles : Submodule ℝ E := (LinearMap.range C.nextAdjoint.toLinearMap)ᗮ

lemma mem_weakCycles_iff (y : E) : y ∈ C.weakCycles ↔
    ∀ u : Y, inner ℝ (C.nextAdjoint u) y = 0 := by
  rw [weakCycles, Submodule.mem_orthogonal]
  constructor
  · intro h u
    exact h _ ⟨u, rfl⟩
  · intro h u hu
    obtain ⟨v, rfl⟩ := hu
    exact h v

def weakBoundaryMap : Z →ₗ[ℝ] C.weakCycles :=
  C.incomingDifferential.toLinearMap.codRestrict C.weakCycles
    (fun v => (C.mem_weakCycles_iff _).mpr (fun u => C.weak_chain u v))

def weakBoundaries : Submodule ℝ C.weakCycles := LinearMap.range C.weakBoundaryMap

abbrev WeakCohomology := C.weakCycles ⧸ C.weakBoundaries

def harmonicWeakCycles : LinearMap.ker C.laplacian.toLinearMap →ₗ[ℝ] C.weakCycles :=
  (C.inclusion.toLinearMap.comp (LinearMap.ker C.laplacian.toLinearMap).subtype).codRestrict
    C.weakCycles (fun h => (C.mem_weakCycles_iff _).mpr (by
      intro u
      change inner ℝ (C.nextAdjoint u) (C.inclusion h) = 0
      rw [C.next_adjoint, ((C.laplacian_eq_zero_iff h).mp h.property).1,
        map_zero, inner_zero_right]))

def harmonicWeakClass : LinearMap.ker C.laplacian.toLinearMap →ₗ[ℝ] C.WeakCohomology :=
  C.weakBoundaries.mkQ.comp C.harmonicWeakCycles

lemma harmonicWeakClass_injective : Function.Injective C.harmonicWeakClass := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro h hh
  have hb : C.harmonicWeakCycles h ∈ C.weakBoundaries := by
    exact (Submodule.Quotient.mk_eq_zero C.weakBoundaries).mp hh
  obtain ⟨v, hv⟩ := hb
  have hv' : C.inclusion h = C.incomingDifferential v := (congrArg Subtype.val hv).symm
  have hz : (h : X) = 0 := by
    apply C.harmonic_boundary_unique h 0 h.property (C.laplacian.map_zero) v
    simpa only [map_zero, sub_zero] using hv'
  exact Subtype.ext hz

variable [CompleteSpace E]

lemma harmonicWeakClass_surjective (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    Function.Surjective C.harmonicWeakClass := by
  intro z
  obtain ⟨x, rfl⟩ := C.weakBoundaries.mkQ_surjective z
  obtain ⟨h, hh, v, hv⟩ := C.weakclosed_exists_harmonic_representative A hA hc x
    ((C.mem_weakCycles_iff x).mp x.property)
  refine ⟨⟨h, hh⟩, ?_⟩
  have hx : x = C.harmonicWeakCycles ⟨h, hh⟩ + C.weakBoundaryMap v := by
    apply Subtype.ext
    exact hv
  change C.weakBoundaries.mkQ (C.harmonicWeakCycles ⟨h, hh⟩) = C.weakBoundaries.mkQ x
  rw [hx, map_add]
  have hb : C.weakBoundaries.mkQ (C.weakBoundaryMap v) = 0 :=
    (Submodule.Quotient.mk_eq_zero C.weakBoundaries).mpr ⟨v, rfl⟩
  rw [hb, add_zero]

/-- Actual harmonic vectors represent the genuine weak cohomology quotient. -/
def harmonicWeakCohomologyEquiv (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    LinearMap.ker C.laplacian.toLinearMap ≃ₗ[ℝ] C.WeakCohomology :=
  LinearEquiv.ofBijective C.harmonicWeakClass
    ⟨C.harmonicWeakClass_injective, C.harmonicWeakClass_surjective A hA hc⟩

theorem finiteDimensional_weakCohomology (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    FiniteDimensional ℝ C.WeakCohomology := by
  letI := finiteDimensional_kernel_of_compact_resolvent C.inclusion C.laplacian
    C.inclusion_injective A hA hc
  exact FiniteDimensional.of_injective (C.harmonicWeakCohomologyEquiv A hA hc).symm.toLinearMap
    (C.harmonicWeakCohomologyEquiv A hA hc).symm.injective

end CodexAIGC.MixedHodge.GraphHilbertComplex.Data

