import CodexAIGCNativeSheafWeightedGradedFunctor

/-! Prepared: finite-in-each-degree native sheaf filtrations admit the genuine
Tate shifts. Actual associated-graded complexes are related by cokernel
index transport; no strictness or purity is included as a conclusion field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory
variable {R : Type} [CommRing R] {X : TopCat}

namespace Increasing
variable {C : Complex R X}

def shift (W : Increasing R X C) (s : ℤ) : Increasing R X C where
  step a := W.step (a+s)
  monotone := fun a b hab => W.monotone (by omega)
  degree_lower n := by
    obtain ⟨a,ha⟩ := W.degree_lower n
    refine ⟨a-s,?_⟩
    exact (congrArg (fun t : ℤ => CategoryTheory.Limits.IsZero
      ((W.step t : Complex R X).X n)) (sub_add_cancel a s)).mpr ha
  degree_upper n := by
    obtain ⟨a,ha⟩ := W.degree_upper n
    refine ⟨a-s,?_⟩
    exact (congrArg (fun t : ℤ => IsIso ((W.step t).arrow.f n))
      (sub_add_cancel a s)).mpr ha
theorem shift_graded_eq (W : Increasing R X C) (s a : ℤ) :
    (W.shift s).graded a = W.graded (a+s) := by
  have h : a-1+s=a+s-1 := by omega
  change CategoryTheory.Limits.cokernel (Subobject.ofLE (W.step (a-1+s))
    (W.step (a+s)) (W.monotone (by omega))) =
    CategoryTheory.Limits.cokernel (Subobject.ofLE (W.step (a+s-1))
    (W.step (a+s)) (W.monotone (by omega)))
  have aux (b c d : ℤ) (hb : b ≤ d) (hc : c ≤ d) (hbc : b = c) :
      CategoryTheory.Limits.cokernel
        (Subobject.ofLE (W.step b) (W.step d) (W.monotone hb)) =
      CategoryTheory.Limits.cokernel
        (Subobject.ofLE (W.step c) (W.step d) (W.monotone hc)) := by
    subst c
    rfl
  exact aux (a-1+s) (a+s-1) (a+s) (by omega) (by omega) h

def shiftGradedIso (W : Increasing R X C) (s a : ℤ) :
    (W.shift s).graded a ≅ W.graded (a+s) :=
  eqToIso (W.shift_graded_eq s a)

end Increasing

namespace Decreasing
variable {C : Complex R X}

def shift (F : Decreasing R X C) (s : ℤ) : Decreasing R X C where
  step p := F.step (p+s)
  antitone := fun p q hpq => F.antitone (by omega)
  degree_lower n := by
    obtain ⟨p,hp⟩ := F.degree_lower n
    refine ⟨p-s,?_⟩
    exact (congrArg (fun t : ℤ => IsIso ((F.step t).arrow.f n))
      (sub_add_cancel p s)).mpr hp
  degree_upper n := by
    obtain ⟨p,hp⟩ := F.degree_upper n
    refine ⟨p-s,?_⟩
    exact (congrArg (fun t : ℤ => CategoryTheory.Limits.IsZero
      ((F.step t : Complex R X).X n)) (sub_add_cancel p s)).mpr hp
end Decreasing

namespace BoundedBifiltered

def tateReindex (C : BoundedBifiltered R X) (k : ℤ) : BoundedBifiltered R X where
  complex := C.complex
  boundedBelow := C.boundedBelow
  weight := C.weight.shift (2*k)
  hodge := C.hodge.shift k

@[simp] theorem tateReindex_weight_step (C : BoundedBifiltered R X) (k a : ℤ) :
    (C.tateReindex k).weight.step a = C.weight.step (a+2*k) := rfl

@[simp] theorem tateReindex_hodge_step (C : BoundedBifiltered R X) (k p : ℤ) :
    (C.tateReindex k).hodge.step p = C.hodge.step (p+k) := rfl

end BoundedBifiltered
end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData