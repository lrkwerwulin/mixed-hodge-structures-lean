import CodexAIGCWeakHilbertClosedBoundaries

/-! Prepared/unverified. Conditional smooth-core regularity bridges. The core
and elliptic regularity premises are explicit analytic hypotheses, not proved
geometric facts; harmonic/core decomposition is derived from them. -/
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

lemma inclusion_mem_weakCycles_iff (x : X) : C.inclusion x ∈ C.weakCycles ↔
    C.differential x = 0 := by
  rw [C.mem_weakCycles_iff]
  constructor
  · intro h
    have he := h (C.differential x)
    rw [C.next_adjoint] at he
    apply C.nextInclusion_injective
    simpa only [map_zero] using inner_self_eq_zero.mp he
  · intro hx u
    rw [C.next_adjoint, hx, map_zero, inner_zero_right]

lemma harmonic_mem_core (S : Submodule ℝ X)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S)
    (h : X) (hh : C.laplacian h = 0) : h ∈ S := by
  apply hreg h
  rw [hh]
  exact Submodule.zero_mem _

lemma weakclosed_laplacian_eq_incoming (t : X) (ht : C.laplacian t ∈ C.weakCycles) :
    C.laplacian t = C.incomingDifferential (C.codifferential t) := by
  have he := (C.mem_weakCycles_iff _).mp ht (C.differential t)
  rw [C.laplacian_apply, inner_add_right, C.weak_chain, add_zero] at he
  have hz : C.nextAdjoint (C.differential t) = 0 := inner_self_eq_zero.mp he
  rw [C.laplacian_apply, hz, zero_add]

variable [CompleteSpace E]

/-- Weak primitives of smooth/core boundaries are derived through a regular
Laplacian solution, rather than required as a separate input. -/
lemma core_boundary_has_core_primitive (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S)
    (hδ : ∀ x ∈ S, C.codifferential x ∈ P)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A))
    (y : E) (hyS : y ∈ S.map C.inclusion.toLinearMap)
    (hyB : y ∈ LinearMap.range C.incomingDifferential.toLinearMap) :
    ∃ v : Z, v ∈ P ∧ C.incomingDifferential v = y := by
  have hy := (C.incoming_range_eq_weakCycles_inf_harmonicComplement A hA hc).le hyB
  have hyH : y ∈ (harmonicSpace (resolvent C.inclusion A))ᗮ := by
    have hk := kernel_map_eq_harmonicSpace C.inclusion C.laplacian
      C.inclusion_injective A hA
    have hyOrth := hy.2
    change y ∈ ((LinearMap.ker C.laplacian.toLinearMap).map C.inclusion.toLinearMap)ᗮ at hyOrth
    rw [hk] at hyOrth
    exact hyOrth
  obtain ⟨t, ht⟩ := solve_delta_on_harmonicComplement C.inclusion C.laplacian A hA
    (C.resolvent_symmetric A hA) hc y hyH
  have htS : t ∈ S := hreg t (ht.symm ▸ hyS)
  have htW : C.laplacian t ∈ C.weakCycles := ht.symm ▸ hy.1
  exact ⟨C.codifferential t, hδ t htS,
    (C.weakclosed_laplacian_eq_incoming t htW).symm.trans ht⟩

lemma core_weakclosed_harmonic_decomposition (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S)
    (hδ : ∀ x ∈ S, C.codifferential x ∈ P)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A))
    (y : E) (hyS : y ∈ S.map C.inclusion.toLinearMap) (hyW : y ∈ C.weakCycles) :
    ∃ h : X, h ∈ S ∧ C.laplacian h = 0 ∧
      ∃ v : Z, v ∈ P ∧ y = C.inclusion h + C.incomingDifferential v := by
  obtain ⟨h, hh, v, hv⟩ := C.weakclosed_exists_harmonic_representative A hA hc y
    ((C.mem_weakCycles_iff y).mp hyW)
  have hhS := C.harmonic_mem_core S hreg h hh
  have hySub : y - C.inclusion h ∈ S.map C.inclusion.toLinearMap :=
    Submodule.sub_mem _ hyS ⟨h, hhS, rfl⟩
  have hsub : y - C.inclusion h = C.incomingDifferential v := by
    rw [hv, add_sub_cancel_left]
  have hyBoundary : y - C.inclusion h ∈ LinearMap.range C.incomingDifferential.toLinearMap :=
    ⟨v, hsub.symm⟩
  obtain ⟨v', hv'P, hv'⟩ := C.core_boundary_has_core_primitive S P hreg hδ A hA hc
    (y - C.inclusion h) hySub hyBoundary
  refine ⟨h, hhS, hh, v', hv'P, ?_⟩
  rw [hv']
  abel

end CodexAIGC.MixedHodge.GraphHilbertComplex.Data

