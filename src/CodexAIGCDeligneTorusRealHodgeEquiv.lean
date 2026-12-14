import CodexAIGCComplexDeligneTorusBigradingEquiv
import CodexAIGCDeligneTorusCoactionConjugation
import CodexAIGCDeligneTorusPointWeightSpaces
import CodexAIGCRealHodgeWeightParts

/-! Conjugation-descended split complex Deligne-torus coactions classify
actual finite-dimensional real Hodge structures on the same original
real carrier. This does not itself construct the real invariant coordinate
Hopf algebra representing Res(C/R) Gm; that algebraic-group descent is
separate from the actual coaction/carrier conjugation proved here. -/
noncomputable section
open scoped DirectSum
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

abbrev DescendedRepresentation :=
  {D : Representation (V := RealComplexification.Carrier V) // CoactionDescends D}

namespace DescendedRepresentation

def toRealHodgeStructure (D : DescendedRepresentation (V := V)) : RealHodgeStructure V where
  component := D.val.component
  internal := D.val.toBigrading.internal
  conjugate p q := (coactionDescends_iff_component_conjugation D.val).mp D.property (p,q)

/-- Genuine original-real weight subspaces, with no extra weight-descent
hypothesis: these use the existing proved real subspace descent. -/
def weightPart (D : DescendedRepresentation (V := V)) (k : ℤ) : Submodule ℝ V :=
  D.toRealHodgeStructure.weightPart k

theorem weightParts_isInternal (D : DescendedRepresentation (V := V)) :
    DirectSum.IsInternal D.weightPart :=
  D.toRealHodgeStructure.weightParts_isInternal

theorem weightPart_complexification (D : DescendedRepresentation (V := V)) (k : ℤ) :
    (D.weightPart k).baseChange ℂ = D.toRealHodgeStructure.complexWeight k :=
  D.toRealHodgeStructure.weightPart_complexification k
end DescendedRepresentation

namespace RealStructure

def toBigrading (H : RealHodgeStructure V) : Bigrading (V := RealComplexification.Carrier V) :=
  ⟨H.component,H.internal⟩

def toDescendedRepresentation (H : RealHodgeStructure V) : DescendedRepresentation (V := V) :=
  ⟨(toBigrading H).toRepresentation, by
    apply (coactionDescends_iff_component_conjugation _).mpr
    intro i
    rw [Bigrading.toRepresentation_component, Bigrading.toRepresentation_component]
    exact H.conjugate i.1 i.2⟩

@[ext] theorem ext {H G : RealHodgeStructure V} (h : ∀ i, H.component i = G.component i) : H = G := by
  cases H with
  | mk a ha ca =>
    cases G with
    | mk b hb cb =>
      have he : a = b := funext h
      subst b
      rfl

theorem toDescendedRepresentation_toRealHodgeStructure (H : RealHodgeStructure V) :
    (toDescendedRepresentation H).toRealHodgeStructure = H := by
  apply ext
  intro i
  exact Bigrading.toRepresentation_component (toBigrading H) i
end RealStructure

namespace DescendedRepresentation

theorem toRealHodgeStructure_toDescendedRepresentation (D : DescendedRepresentation (V := V)) :
    RealStructure.toDescendedRepresentation D.toRealHodgeStructure = D := by
  apply Subtype.ext
  exact Representation.toBigrading_toRepresentation D.val
end DescendedRepresentation

/-- Actual real Hodge structures and conjugation-descended algebraic split
complex coactions are equivalent on the same true complexification. -/
def descendedRepresentationRealHodgeEquiv : DescendedRepresentation (V := V) ≃ RealHodgeStructure V where
  toFun := DescendedRepresentation.toRealHodgeStructure
  invFun := RealStructure.toDescendedRepresentation
  left_inv := DescendedRepresentation.toRealHodgeStructure_toDescendedRepresentation
  right_inv := RealStructure.toDescendedRepresentation_toRealHodgeStructure

theorem realHodge_component_point_eigenspace (H : RealHodgeStructure V)
    (p q : ℤ) (x : RealComplexification.Carrier V) :
    x ∈ H.component (p,q) ↔ ∀ z : Points,
      (RealStructure.toDescendedRepresentation H).val.pointAction z x =
        ((z.1 : ℂ)^(-p) * (z.2 : ℂ)^(-q)) • x := by
  have he := Representation.component_point_eigenspace (RealStructure.toBigrading H).toRepresentation p q x
  rw [Bigrading.toRepresentation_component] at he
  exact he

end CodexAIGC.MixedHodge.ComplexDeligneTorus