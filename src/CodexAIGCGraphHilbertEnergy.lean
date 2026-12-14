import CodexAIGCCompactResolventDecomposition

/-! Prepared/unverified. Genuine graph-domain adjoint pair and cochain energy.
Adjoint identities and the weak cochain equation are operator data; neither an energy
identity nor a characterization/finiteness of harmonic vectors is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
namespace CodexAIGC.MixedHodge.GraphHilbertComplex
variable {X Y Z E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Domain inclusions, an actual cochain pair, and its genuine adjoint pairing.
Y and Z can carry graph norms, so the operators need not be bounded on the
ambient Hilbert spaces F and G. The incoming differential lands in E,
not in the Laplacian graph domain X. -/
structure Data (X Y Z E F G : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  inclusion : X →L[ℝ] E
  nextInclusion : Y →L[ℝ] F
  prevInclusion : Z →L[ℝ] G
  inclusion_injective : Function.Injective inclusion
  nextInclusion_injective : Function.Injective nextInclusion
  prevInclusion_injective : Function.Injective prevInclusion
  differential : X →L[ℝ] Y
  codifferential : X →L[ℝ] Z
  nextAdjoint : Y →L[ℝ] E
  incomingDifferential : Z →L[ℝ] E
  next_adjoint : ∀ u x, inner ℝ (nextAdjoint u) (inclusion x) =
    inner ℝ (nextInclusion u) (nextInclusion (differential x))
  prev_adjoint : ∀ v x, inner ℝ (incomingDifferential v) (inclusion x) =
    inner ℝ (prevInclusion v) (prevInclusion (codifferential x))
  weak_chain : ∀ u v, inner ℝ (nextAdjoint u) (incomingDifferential v) = 0

namespace Data
variable (C : Data X Y Z E F G)

def laplacian : X →L[ℝ] E :=
  C.nextAdjoint.comp C.differential +
    C.incomingDifferential.comp C.codifferential

lemma laplacian_apply (x : X) : C.laplacian x =
    C.nextAdjoint (C.differential x) +
      C.incomingDifferential (C.codifferential x) := rfl

lemma energy_identity (x : X) : inner ℝ (C.laplacian x) (C.inclusion x) =
    inner ℝ (C.nextInclusion (C.differential x)) (C.nextInclusion (C.differential x)) +
    inner ℝ (C.prevInclusion (C.codifferential x)) (C.prevInclusion (C.codifferential x)) := by
  rw [laplacian_apply, inner_add_left, C.next_adjoint, C.prev_adjoint]

lemma laplacian_eq_zero_iff (x : X) : C.laplacian x = 0 ↔
    C.differential x = 0 ∧ C.codifferential x = 0 := by
  constructor
  · intro hx
    have he := C.energy_identity x
    rw [hx, inner_zero_left] at he
    have hn := real_inner_self_nonneg (x := C.nextInclusion (C.differential x))
    have hp := real_inner_self_nonneg (x := C.prevInclusion (C.codifferential x))
    have hd : inner ℝ (C.nextInclusion (C.differential x))
        (C.nextInclusion (C.differential x)) = 0 := by linarith
    have hc : inner ℝ (C.prevInclusion (C.codifferential x))
        (C.prevInclusion (C.codifferential x)) = 0 := by linarith
    refine ⟨?_, ?_⟩
    · apply C.nextInclusion_injective
      simpa only [map_zero] using (inner_self_eq_zero.mp hd)
    · apply C.prevInclusion_injective
      simpa only [map_zero] using (inner_self_eq_zero.mp hc)
  · rintro ⟨hd, hc⟩
    simp only [laplacian_apply, hd, hc, map_zero, add_zero]

lemma laplacian_kernel_eq : LinearMap.ker C.laplacian.toLinearMap =
    LinearMap.ker C.differential.toLinearMap ⊓ LinearMap.ker C.codifferential.toLinearMap := by
  ext x
  exact C.laplacian_eq_zero_iff x

/-- Symmetry is derived from the two genuine adjoint pairings. -/
lemma laplacian_symmetric (x y : X) :
    inner ℝ (C.laplacian x) (C.inclusion y) =
      inner ℝ (C.inclusion x) (C.laplacian y) := by
  rw [laplacian_apply, laplacian_apply, inner_add_left, inner_add_right,
    C.next_adjoint, C.prev_adjoint]
  rw [real_inner_comm (C.nextAdjoint (C.differential y)) (C.inclusion x),
    C.next_adjoint, real_inner_comm (C.nextInclusion (C.differential x)) (C.nextInclusion (C.differential y)),
    real_inner_comm (C.incomingDifferential (C.codifferential y)) (C.inclusion x),
    C.prev_adjoint, real_inner_comm (C.prevInclusion (C.codifferential x)) (C.prevInclusion (C.codifferential y))]

end Data
end CodexAIGC.MixedHodge.GraphHilbertComplex


