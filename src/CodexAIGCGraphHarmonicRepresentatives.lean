import CodexAIGCGraphHilbertEnergy

/-! Prepared/unverified. Weak Hilbert harmonic representatives. Incoming maps
land in the ambient E, not in the Laplacian graph domain. Identification with
smooth de Rham cohomology requires separate density/elliptic regularity proofs. -/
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

lemma resolvent_symmetric (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = C.inclusion x + C.laplacian x) :
    (resolvent C.inclusion A).toLinearMap.IsSymmetric := by
  intro u v
  obtain ⟨x, rfl⟩ := A.surjective u
  obtain ⟨y, rfl⟩ := A.surjective v
  change inner ℝ (resolvent C.inclusion A (A x)) (A y) =
    inner ℝ (A x) (resolvent C.inclusion A (A y))
  rw [resolvent_apply, resolvent_apply, A.symm_apply_apply, A.symm_apply_apply,
    hA x, hA y, inner_add_left, inner_add_right, C.laplacian_symmetric]

lemma harmonic_boundary_orthogonal (h : X) (hh : C.laplacian h = 0) (v : Z) :
    inner ℝ (C.incomingDifferential v) (C.inclusion h) = 0 := by
  have hδ : C.codifferential h = 0 := ((C.laplacian_eq_zero_iff h).mp hh).2
  rw [C.prev_adjoint, hδ, map_zero, inner_zero_right]

lemma harmonic_boundary_unique (h h' : X)
    (hh : C.laplacian h = 0) (hh' : C.laplacian h' = 0)
    (v : Z) (hv : C.inclusion h - C.inclusion h' = C.incomingDifferential v) : h = h' := by
  have hhsub : C.laplacian (h - h') = 0 := by rw [map_sub, hh, hh', sub_self]
  have he := C.harmonic_boundary_orthogonal (h - h') hhsub v
  rw [← hv, ← C.inclusion.map_sub] at he
  have hz : C.inclusion (h - h') = 0 := inner_self_eq_zero.mp he
  have hs : h - h' = 0 := C.inclusion_injective (by simpa only [map_zero] using hz)
  exact sub_eq_zero.mp hs

variable [CompleteSpace E]

lemma weakclosed_exists_harmonic_representative (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A))
    (y : E) (hy : ∀ u : Y, inner ℝ (C.nextAdjoint u) y = 0) :
    ∃ h : X, C.laplacian h = 0 ∧ ∃ v : Z, y = C.inclusion h + C.incomingDifferential v := by
  have hcompl := kernel_range_isCompl C.inclusion C.laplacian
    C.inclusion_injective A hA (C.resolvent_symmetric A hA) hc
  have hmem : y ∈
      (LinearMap.ker C.laplacian.toLinearMap).map C.inclusion.toLinearMap ⊔
        LinearMap.range C.laplacian.toLinearMap := by
    rw [hcompl.sup_eq_top]
    trivial
  obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨h, hh, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hw
  change C.inclusion h + C.laplacian t = y at he
  have hd : C.differential h = 0 := ((C.laplacian_eq_zero_iff h).mp hh).1
  have hih : inner ℝ (C.nextAdjoint (C.differential t)) (C.inclusion h) = 0 := by
    rw [C.next_adjoint, hd, map_zero, inner_zero_right]
  have hi := congrArg (fun a : E => inner ℝ (C.nextAdjoint (C.differential t)) a) he
  rw [inner_add_right, C.laplacian_apply, inner_add_right,
    hy, hih, C.weak_chain, zero_add, add_zero] at hi
  have hz : C.nextAdjoint (C.differential t) = 0 := inner_self_eq_zero.mp hi
  rw [C.laplacian_apply, hz, zero_add] at he
  exact ⟨h, hh, C.codifferential t, he.symm⟩

theorem weakclosed_existsUnique_harmonic_representative (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A))
    (y : E) (hy : ∀ u : Y, inner ℝ (C.nextAdjoint u) y = 0) :
    ∃! h : X, C.laplacian h = 0 ∧ ∃ v : Z, y = C.inclusion h + C.incomingDifferential v := by
  obtain ⟨h, hh, v, hv⟩ := C.weakclosed_exists_harmonic_representative A hA hc y hy
  refine ⟨h, ⟨hh, v, hv⟩, ?_⟩
  rintro h' ⟨hh', v', hv'⟩
  apply C.harmonic_boundary_unique h' h hh' hh (v - v')
  have he : C.inclusion h' + C.incomingDifferential v' =
      C.inclusion h + C.incomingDifferential v := hv'.symm.trans hv
  have he' : C.inclusion h' - C.inclusion h =
      C.incomingDifferential v - C.incomingDifferential v' := by
    exact (sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using he))
  simpa only [map_sub] using he'

end CodexAIGC.MixedHodge.GraphHilbertComplex.Data

