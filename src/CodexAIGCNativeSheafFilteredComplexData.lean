import Mathlib.Algebra.Homology.Embedding.CochainComplex
import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Subobject.Limits

/-! Prepared foundations only, not a claimed sheaf MHC factory. Filtrations
are actual subcomplexes of native module-valued sheaves, with finite bounds
in each degree. Associated grades are actual cokernel complexes. Hypercohomology
purity and strictness will be formulated using a derived Γ construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits TopologicalSpace
variable (R : Type) [CommRing R] (X : TopCat)
abbrev Complex := CochainComplex (NativeModuleSheaves.ModuleSheaf R X) ℤ

structure Increasing (C : Complex R X) where
  step : ℤ → Subobject C
  monotone : Monotone step
  degree_lower : ∀ n : ℤ, ∃ a : ℤ, IsZero ((step a : Complex R X).X n)
  degree_upper : ∀ n : ℤ, ∃ a : ℤ, IsIso ((step a).arrow.f n)

structure Decreasing (C : Complex R X) where
  step : ℤ → Subobject C
  antitone : Antitone step
  degree_lower : ∀ n : ℤ, ∃ p : ℤ, IsIso ((step p).arrow.f n)
  degree_upper : ∀ n : ℤ, ∃ p : ℤ, IsZero ((step p : Complex R X).X n)

namespace Increasing
variable {R X} {C : Complex R X}

def gradedInclusion (W : Increasing R X C) (a : ℤ) :
    (W.step (a-1) : Complex R X) ⟶ (W.step a : Complex R X) :=
  Subobject.ofLE _ _ (W.monotone (by omega))

def graded (W : Increasing R X C) (a : ℤ) : Complex R X :=
  cokernel (W.gradedInclusion a)

def gradedProjection (W : Increasing R X C) (a : ℤ) :
    (W.step a : Complex R X) ⟶ W.graded a :=
  cokernel.π (W.gradedInclusion a)

@[reassoc (attr := simp)] theorem gradedInclusion_projection
    (W : Increasing R X C) (a : ℤ) : W.gradedInclusion a ≫ W.gradedProjection a = 0 :=
  cokernel.condition _

end Increasing

structure BoundedFiltered where
  complex : Complex R X
  boundedBelow : ∃ N : ℤ, complex.IsStrictlyGE N
  weight : Increasing R X complex

structure BoundedBifiltered where
  complex : Complex R X
  boundedBelow : ∃ N : ℤ, complex.IsStrictlyGE N
  weight : Increasing R X complex
  hodge : Decreasing R X complex

namespace BoundedBifiltered
variable {R X}

/-- The true induced F subcomplex in GrW: the image of Fp intersect Wa. -/
def gradedHodgeStep (C : BoundedBifiltered R X) (a p : ℤ) :
    Subobject (C.weight.graded a) :=
  imageSubobject (Subobject.ofLE (C.weight.step a ⊓ C.hodge.step p)
    (C.weight.step a) inf_le_left ≫ C.weight.gradedProjection a)

end BoundedBifiltered
end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData