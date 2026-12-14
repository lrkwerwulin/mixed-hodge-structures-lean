import CodexAIGCDeligneTorusCoordinateConjugation
import CodexAIGCRealComplexification

/-! Actual conjugate-semilinear descent square on the complexification
of a real space. Both tensor factors are conjugated: coefficients and
character indices on the coordinate algebra, and canonical complexification
conjugation on the carrier. -/
noncomputable section
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

def coordinateConjugationLinear : CoordinateAlgebra →ₛₗ[starRingEnd ℂ] CoordinateAlgebra where
  toFun := coordinateConjugation
  map_add' := map_add coordinateConjugation
  map_smul' := coordinateConjugation_smul

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

def coactionConjugation : CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V
    →ₛₗ[starRingEnd ℂ] CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V :=
  TensorProduct.map coordinateConjugationLinear RealComplexification.conj.toLinearMap

@[simp] theorem coactionConjugation_tmul (f : CoordinateAlgebra)
    (x : RealComplexification.Carrier V) :
    coactionConjugation (f ⊗ₜ[ℂ] x) =
      coordinateConjugation f ⊗ₜ[ℂ] RealComplexification.conj x := rfl

/-- The actual coaction intertwines canonical conjugation with conjugation
of both tensor factors. This is a conclusion to characterize, not a field
in the algebraic representation. -/
def CoactionDescends (D : Representation (V := RealComplexification.Carrier V)) : Prop :=
  ∀ x, D.coaction (RealComplexification.conj x) = coactionConjugation (D.coaction x)

/-- Descent can be checked on the genuinely derived character summands. -/
theorem coactionDescends_iff_weight (D : Representation (V := RealComplexification.Carrier V)) :
    CoactionDescends D ↔ ∀ i x, x ∈ D.weightSpace i →
      RealComplexification.conj x ∈ D.weightSpace i.swap := by
  constructor
  · intro h i x hx
    apply (D.mem_weightSpace _ _).mpr
    rw [h x, (D.mem_weightSpace _ _).mp hx, coactionConjugation_tmul,
      coordinateConjugation_character]
  · intro h
    let left : RealComplexification.Carrier V →ₛₗ[starRingEnd ℂ]
        CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V :=
      D.coaction.comp RealComplexification.conj.toLinearMap
    let right : RealComplexification.Carrier V →ₛₗ[starRingEnd ℂ]
        CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V :=
      coactionConjugation.comp D.coaction
    have hker : (⨆ i, D.weightSpace i) ≤ LinearMap.ker (left-right) := by
      apply iSup_le
      intro i x hx
      change left x - right x = 0
      apply sub_eq_zero.mpr
      change D.coaction (RealComplexification.conj x) = coactionConjugation (D.coaction x)
      rw [(D.mem_weightSpace _ _).mp (h i x hx),
        (D.mem_weightSpace _ _).mp hx, coactionConjugation_tmul,
        coordinateConjugation_character]
    rw [D.weightSpaces_span] at hker
    intro x
    have hx := hker (show x ∈ (⊤ : Submodule ℂ (RealComplexification.Carrier V)) from trivial)
    change left x - right x = 0 at hx
    exact sub_eq_zero.mp hx

/-- Actual weight-subspace conjugation equality is equivalent to descent. -/
theorem coactionDescends_iff_weight_conjugation
    (D : Representation (V := RealComplexification.Carrier V)) :
    CoactionDescends D ↔ ∀ i,
      RealComplexification.conjSubmodule (D.weightSpace i) = D.weightSpace i.swap := by
  rw [coactionDescends_iff_weight]
  constructor
  · intro h i
    ext x
    rw [RealComplexification.mem_conjSubmodule]
    constructor
    · intro hx
      simpa only [RealComplexification.conj_conj] using h i (RealComplexification.conj x) hx
    · intro hx
      simpa only [Prod.swap_swap] using h i.swap x hx
  · intro h i x hx
    rw [← h i, RealComplexification.mem_conjSubmodule]
    simpa only [RealComplexification.conj_conj] using hx

/-- The source's type (p,q) conjugates to type (q,p), on the actual
complexification rather than a freely supplied involution. -/
theorem coactionDescends_iff_component_conjugation
    (D : Representation (V := RealComplexification.Carrier V)) :
    CoactionDescends D ↔ ∀ i,
      RealComplexification.conjSubmodule (D.component i) = D.component i.swap := by
  rw [coactionDescends_iff_weight_conjugation]
  constructor
  · intro h i
    simpa [Representation.component, indexEquiv, Prod.swap] using h (indexEquiv i)
  · intro h i
    simpa [Representation.component, indexEquiv, Prod.swap] using h (indexEquiv i)

end CodexAIGC.MixedHodge.ComplexDeligneTorus