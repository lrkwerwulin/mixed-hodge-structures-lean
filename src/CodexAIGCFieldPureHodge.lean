import CodexAIGCFieldComplexification
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
/-- Full opposedness: both intersection zero and sum equal to the whole space. -/
def IsFieldPure (weight : ℤ) (F : DecreasingFiltration ℂ (Carrier (K:=K) V)) : Prop :=
  ∀ p : ℤ, IsCompl (F.step p) (conjSubmodule (F.step (weight - p + 1)))

structure FieldPureHodgeStructure (K V : Type*) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (weight : ℤ) where
  hodge : DecreasingFiltration ℂ (Carrier (K:=K) V)
  opposed : IsFieldPure weight hodge

namespace FieldPureHodgeStructure

variable {k : ℤ}

/-- Off the prescribed weight, a Hodge component is zero. -/
def component (H : FieldPureHodgeStructure K V k) (p q : ℤ) : Submodule ℂ (Carrier (K:=K) V) :=
  if p + q = k then H.hodge.step p ⊓ conjSubmodule (H.hodge.step q) else ⊥

theorem component_on_weight (H : FieldPureHodgeStructure K V k) (p q : ℤ)
    (h : p + q = k) :
    H.component p q = H.hodge.step p ⊓ conjSubmodule (H.hodge.step q) := by
  simp [component, h]

theorem component_off_weight (H : FieldPureHodgeStructure K V k) (p q : ℤ)
    (h : p + q ≠ k) : H.component p q = ⊥ := by simp [component, h]

/-- Conjugation exchanges the two Hodge indices. -/
@[simp] theorem conj_component (H : FieldPureHodgeStructure K V k) (p q : ℤ) :
    conjSubmodule (H.component p q) = H.component q p := by
  by_cases h : p + q = k
  · have h' : q + p = k := by omega
    simp [component, h, h', inf_comm]
  · have h' : q + p ≠ k := by omega
    simp [component, h, h']

/-- A Tate reindexing shifts the weight by twice the index. -/
def twistFiltration (H : FieldPureHodgeStructure K V k) (r : ℤ) :
    FieldPureHodgeStructure K V (k - 2 * r) where
  hodge := H.hodge.shift r
  opposed := by
    intro p
    change IsCompl (H.hodge.step (p + r))
      (conjSubmodule (H.hodge.step ((k - 2 * r) - p + 1 + r)))
    have h : (k - 2 * r) - p + 1 + r = k - (p + r) + 1 := by omega
    rw [h]
    exact H.opposed (p + r)

end FieldPureHodgeStructure
namespace FieldComplexification

omit [FiniteDimensional K V] in
theorem realConjSubmodule_comap_complexEquiv (P : Submodule ℂ (Carrier (K:=K) V)) :
    RealComplexification.conjSubmodule (P.comap CoefficientRealification.complexEquiv.toLinearMap)=
      (conjSubmodule P).comap CoefficientRealification.complexEquiv.toLinearMap := by
  ext x
  simp only [RealComplexification.mem_conjSubmodule,Submodule.mem_comap,mem_conjSubmodule,
    LinearEquiv.coe_coe,CoefficientRealification.complexEquiv_conj]

end FieldComplexification

namespace FieldMixedHodgeStructure

def gradedPure (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    FieldPureHodgeStructure K (H.weight.Graded n) n where
  hodge := inducedFieldGradedHodge H.weight H.hodge n
  opposed := by
    intro p
    let e := CoefficientRealification.complexEquiv (R:=K) (V:=H.weight.Graded n)
    have hp := H.graded_pure n p
    change IsCompl (((inducedFieldGradedHodge H.weight H.hodge n).step p).comap e.toLinearMap)
      (RealComplexification.conjSubmodule
        (((inducedFieldGradedHodge H.weight H.hodge n).step (n-p+1)).comap e.toLinearMap)) at hp
    rw [FieldComplexification.realConjSubmodule_comap_complexEquiv] at hp
    have hh := (Submodule.orderIsoMapComap e).isCompl_iff.mp hp
    change IsCompl ((((inducedFieldGradedHodge H.weight H.hodge n).step p).comap e.toLinearMap).map e.toLinearMap)
      (((conjSubmodule ((inducedFieldGradedHodge H.weight H.hodge n).step (n-p+1))).comap e.toLinearMap).map e.toLinearMap) at hh
    simpa only [Submodule.map_comap_eq_of_surjective e.surjective] using hh

end FieldMixedHodgeStructure
end CodexAIGC.MixedHodge