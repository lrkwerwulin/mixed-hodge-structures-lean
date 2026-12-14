import CodexAIGCCochainTensorFinite
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory
open scoped DirectSum TensorProduct
variable {K : Type u} [Field K]

def trivialFiltration (V : Type*) [AddCommGroup V] [Module K V] : DecreasingFiltration K V where
  step p := if p≤0 then ⊤ else ⊥
  antitone := by
    intro i j hij
    by_cases hi : i≤0 <;> by_cases hj : j≤0 <;> simp [hi,hj]
    omega
  bounded := ⟨0,1,by simp,by simp⟩

def triviallyBifiltered (C : CochainComplex (ModuleCat.{u} K) ℤ) : BifilteredCochainComplex.{u} K where
  complex := C
  weight n := (trivialFiltration (C.X n)).reverse
  weight_preserves := by
    intro i j a
    change Submodule.map (C.d i j).hom (if -a≤0 then ⊤ else ⊥) ≤ (if -a≤0 then ⊤ else ⊥)
    by_cases h : -a≤0 <;> simp [h]
  filtration n := trivialFiltration (C.X n)
  filtration_preserves := by
    intro i j p
    change Submodule.map (C.d i j).hom (if p≤0 then ⊤ else ⊥) ≤ (if p≤0 then ⊤ else ⊥)
    by_cases h : p≤0 <;> simp [h]

theorem triviallyBifiltered_strict (C : CochainComplex (ModuleCat.{u} K) ℤ) :
    (triviallyBifiltered C).DifferentialStrict := by
  intro n p
  change Submodule.map (C.d n (n+1)).hom (if p≤0 then ⊤ else ⊥)=
    LinearMap.range (C.d n (n+1)).hom ⊓ (if p≤0 then ⊤ else ⊥)
  by_cases h : p≤0 <;> simp [h]

/-- Unconditional field-valued Kunneth for actual mathlib cochain tensor products. -/
def unfilteredKunnethEquiv (C D : CochainComplex (ModuleCat.{u} K) ℤ) (n : ℤ) :
    (complex C D).homology n ≃ₗ[K]
      ⨁ ij : DegreeIndex n, C.homology ij.val.1 ⊗[K] D.homology ij.val.2 :=
  kunnethEquiv (triviallyBifiltered C) (triviallyBifiltered D)
    (triviallyBifiltered_strict C) (triviallyBifiltered_strict D) n

theorem unfilteredTensorCohomology_finite (C D : CochainComplex (ModuleCat.{u} K) ℤ)
    (N M n : ℤ) [C.IsStrictlyGE N] [D.IsStrictlyGE M]
    (hC : ∀ i, FiniteDimensional K (C.homology i))
    (hD : ∀ j, FiniteDimensional K (D.homology j)) :
    FiniteDimensional K ((complex C D).homology n) := by
  letI : (triviallyBifiltered C).complex.IsStrictlyGE N := ‹C.IsStrictlyGE N›
  letI : (triviallyBifiltered D).complex.IsStrictlyGE M := ‹D.IsStrictlyGE M›
  exact tensorCohomology_finite (triviallyBifiltered C) (triviallyBifiltered D)
    (triviallyBifiltered_strict C) (triviallyBifiltered_strict D) N M n hC hD
end CodexAIGC.MixedHodge.CochainTensor

