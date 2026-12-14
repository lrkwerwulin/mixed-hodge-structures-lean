import CodexAIGCKahlerComplexFrame
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Actual complementary complex type subspaces of C tensor_R M,
with conjugation proved from the concrete paired-frame basis. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

def frameHolomorphicSubspace (b : PairedFrame n M) : Submodule ℂ (Carrier M) :=
  Submodule.span ℂ (Set.range (holomorphicFrame b))

def frameAntiholomorphicSubspace (b : PairedFrame n M) : Submodule ℂ (Carrier M) :=
  Submodule.span ℂ (Set.range (antiholomorphicFrame b))

private theorem holomorphic_range_basis (b : PairedFrame n M) :
    Set.range (holomorphicFrame b) = polarizedFrameBasis b '' {i | i.2 = 0} := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(a,0), rfl, polarizedFrameBasis_zero b a⟩
  · rintro ⟨⟨a,j⟩,hj,rfl⟩
    change j = 0 at hj
    subst j
    exact ⟨a, (polarizedFrameBasis_zero b a).symm⟩

private theorem antiholomorphic_range_basis (b : PairedFrame n M) :
    Set.range (antiholomorphicFrame b) = polarizedFrameBasis b '' {i | i.2 = 1} := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(a,1), rfl, polarizedFrameBasis_one b a⟩
  · rintro ⟨⟨a,j⟩,hj,rfl⟩
    change j = 1 at hj
    subst j
    exact ⟨a, (polarizedFrameBasis_one b a).symm⟩

theorem frame_type_subspaces_isCompl (b : PairedFrame n M) :
    IsCompl (frameHolomorphicSubspace b) (frameAntiholomorphicSubspace b) := by
  rw [frameHolomorphicSubspace, frameAntiholomorphicSubspace,
    holomorphic_range_basis, antiholomorphic_range_basis]
  apply (polarizedFrameBasis b).linearIndependent.isCompl_span_image
    (polarizedFrameBasis b).span_eq
  have hc : {i : Fin n × Fin 2 | i.2 = 1} = {i | i.2 = 0}ᶜ := by
    ext ⟨a,j⟩
    fin_cases j <;> simp
  rw [hc]
  exact isCompl_compl

@[simp] theorem frame_holomorphic_conjugate (b : PairedFrame n M) :
    conjSubmodule (frameHolomorphicSubspace b) = frameAntiholomorphicSubspace b := by
  rw [conjSubmodule, frameHolomorphicSubspace, Submodule.map_span,
    frameAntiholomorphicSubspace]
  congr 1
  ext x
  constructor
  · rintro ⟨y,⟨a,rfl⟩,rfl⟩
    exact ⟨a,(conj_holomorphicFrame b a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨holomorphicFrame b a,⟨a,rfl⟩,conj_holomorphicFrame b a⟩

@[simp] theorem frame_antiholomorphic_conjugate (b : PairedFrame n M) :
    conjSubmodule (frameAntiholomorphicSubspace b) = frameHolomorphicSubspace b := by
  rw [← frame_holomorphic_conjugate, conjSubmodule_conjSubmodule]

end CodexAIGC.MixedHodge.KahlerCovectorOperators