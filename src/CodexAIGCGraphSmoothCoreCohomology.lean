import CodexAIGCGraphSmoothCoreRegularity

/-! Prepared/unverified. Actual smooth-core cycles and boundaries, under
explicit operator/core preservation and elliptic regularity premises.
No smooth primitive, harmonic regularity, or cohomology isomorphism is input. -/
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

def smoothCycles (S : Submodule ℝ X) : Submodule ℝ E :=
  S.map C.inclusion.toLinearMap ⊓ C.weakCycles

/-- On the actual graph core this cycle condition is the genuine d-kernel. -/
lemma inclusion_mem_smoothCycles_iff (S : Submodule ℝ X) (x : X) :
    C.inclusion x ∈ C.smoothCycles S ↔ x ∈ S ∧ C.differential x = 0 := by
  constructor
  · rintro ⟨⟨y, hy, hxy⟩, hx⟩
    have he : y = x := C.inclusion_injective hxy
    exact ⟨he ▸ hy, (C.inclusion_mem_weakCycles_iff x).mp hx⟩
  · rintro ⟨hS, hd⟩
    exact ⟨⟨x, hS, rfl⟩, (C.inclusion_mem_weakCycles_iff x).mpr hd⟩

def smoothBoundaryMap (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap) :
    P →ₗ[ℝ] C.smoothCycles S :=
  (C.incomingDifferential.toLinearMap.comp P.subtype).codRestrict (C.smoothCycles S)
    (fun v => ⟨hin v v.property, (C.mem_weakCycles_iff _).mpr (fun u => C.weak_chain u v)⟩)

def smoothBoundaries (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap) :
    Submodule ℝ (C.smoothCycles S) := LinearMap.range (C.smoothBoundaryMap S P hin)

abbrev SmoothCohomology (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap) :=
  C.smoothCycles S ⧸ C.smoothBoundaries S P hin

def harmonicSmoothCycles (S : Submodule ℝ X)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S) :
    LinearMap.ker C.laplacian.toLinearMap →ₗ[ℝ] C.smoothCycles S :=
  (C.inclusion.toLinearMap.comp (LinearMap.ker C.laplacian.toLinearMap).subtype).codRestrict
    (C.smoothCycles S) (fun h => ⟨⟨h, C.harmonic_mem_core S hreg h h.property, rfl⟩,
      (C.inclusion_mem_weakCycles_iff h).mpr ((C.laplacian_eq_zero_iff h).mp h.property).1⟩)

def harmonicSmoothClass (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S) :
    LinearMap.ker C.laplacian.toLinearMap →ₗ[ℝ] C.SmoothCohomology S P hin :=
  (C.smoothBoundaries S P hin).mkQ.comp (C.harmonicSmoothCycles S hreg)

lemma harmonicSmoothClass_injective (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S) :
    Function.Injective (C.harmonicSmoothClass S P hin hreg) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro h hh
  have hb : C.harmonicSmoothCycles S hreg h ∈ C.smoothBoundaries S P hin :=
    (Submodule.Quotient.mk_eq_zero _).mp hh
  obtain ⟨v, hv⟩ := hb
  have hv' : C.inclusion h = C.incomingDifferential v := (congrArg Subtype.val hv).symm
  have hz : (h : X) = 0 := by
    apply C.harmonic_boundary_unique h 0 h.property (C.laplacian.map_zero) v
    simpa only [map_zero, sub_zero] using hv'
  exact Subtype.ext hz

variable [CompleteSpace E]

lemma harmonicSmoothClass_surjective (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S)
    (hδ : ∀ x ∈ S, C.codifferential x ∈ P)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    Function.Surjective (C.harmonicSmoothClass S P hin hreg) := by
  intro z
  obtain ⟨y, rfl⟩ := (C.smoothBoundaries S P hin).mkQ_surjective z
  obtain ⟨h, hhS, hh, v, hvP, hv⟩ := C.core_weakclosed_harmonic_decomposition
    S P hreg hδ A hA hc y y.property.1 y.property.2
  refine ⟨⟨h, hh⟩, ?_⟩
  have hy : y = C.harmonicSmoothCycles S hreg ⟨h, hh⟩ + C.smoothBoundaryMap S P hin ⟨v, hvP⟩ := by
    apply Subtype.ext
    exact hv
  change (C.smoothBoundaries S P hin).mkQ (C.harmonicSmoothCycles S hreg ⟨h, hh⟩) =
    (C.smoothBoundaries S P hin).mkQ y
  rw [hy, map_add]
  have hb : (C.smoothBoundaries S P hin).mkQ (C.smoothBoundaryMap S P hin ⟨v, hvP⟩) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨v, hvP⟩, rfl⟩
  rw [hb, add_zero]

def harmonicSmoothCohomologyEquiv (S : Submodule ℝ X) (P : Submodule ℝ Z)
    (hin : ∀ v ∈ P, C.incomingDifferential v ∈ S.map C.inclusion.toLinearMap)
    (hreg : ∀ x : X, C.laplacian x ∈ S.map C.inclusion.toLinearMap → x ∈ S)
    (hδ : ∀ x ∈ S, C.codifferential x ∈ P)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = C.inclusion x + C.laplacian x)
    (hc : IsCompactOperator (resolvent C.inclusion A)) :
    LinearMap.ker C.laplacian.toLinearMap ≃ₗ[ℝ] C.SmoothCohomology S P hin :=
  LinearEquiv.ofBijective (C.harmonicSmoothClass S P hin hreg)
    ⟨C.harmonicSmoothClass_injective S P hin hreg,
      C.harmonicSmoothClass_surjective S P hin hreg hδ A hA hc⟩

end CodexAIGC.MixedHodge.GraphHilbertComplex.Data
