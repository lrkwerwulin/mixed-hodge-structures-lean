import CodexAIGCFieldMixedHodgeStructure
import CodexAIGCCoefficientHodgeNumbers
import Mathlib.Data.Int.Interval

/-! Actual Hodge dimensions and finite Laurent-polynomial support for
mixed structures over real coefficient fields. Finiteness is derived
from weight bounds and the actual pure graded decompositions. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge

namespace CoefficientHodgeStructure
variable {R : Type*} [CommRing R] [Algebra R ℝ]
  {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]

theorem finite_hodgeNumber_support (H : CoefficientHodgeStructure R V) :
    {i : ℤ × ℤ | H.hodgeNumber i.1 i.2≠0}.Finite := by
  apply H.realHodge.finite_support.subset
  intro i hi
  by_contra h
  have hz : H.realHodge.component i=⊥ := by simpa using h
  have hn : H.hodgeNumber i.1 i.2=0 := by
    change Module.finrank ℂ (H.realHodge.component (i.1,i.2))=0
    exact (LinearEquiv.ofEq _ _ hz).finrank_eq.trans (by simp)
  exact hi hn

end CoefficientHodgeStructure

namespace FieldMixedHodgeStructure
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def hodgeNumber (H : FieldMixedHodgeStructure K V) (p q : ℤ) : ℕ :=
  (H.graded (p+q)).hodgeNumber p q

theorem hodgeNumber_symmetry (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.hodgeNumber p q=H.hodgeNumber q p := by
  exact ((H.graded (p+q)).hodgeNumber_symmetry p q).trans
    (congrArg (fun n : ℤ => (H.graded n).hodgeNumber q p) (add_comm p q))

/-- A weight occurs exactly when one of its Hodge components has positive dimension. -/
theorem graded_nonsubsingleton_iff_exists_hodgeNumber
    (H : FieldMixedHodgeStructure K V) (m : ℤ) :
    (¬ Subsingleton (H.weight.Graded m)) ↔
      ∃ p q : ℤ, p + q = m ∧ H.hodgeNumber p q ≠ 0 := by
  constructor
  · intro hm
    by_contra hn
    let P := (H.graded m).realHodge
    have hcomponents : ∀ i, P.component i = ⊥ := by
      rintro ⟨p, q⟩
      by_cases hpq : p + q = m
      · have hz : H.hodgeNumber p q = 0 := by
          by_contra h
          exact hn ⟨p, q, hpq, h⟩
        exact Submodule.finrank_eq_zero.mp
          ((congrArg (fun a : ℤ => (H.graded a).hodgeNumber p q) hpq).symm.trans hz)
      · exact H.graded_isWeight m (p, q) hpq
    let A := RealComplexification.Carrier (CoefficientRealification.Carrier K (H.weight.Graded m))
    have htop : (⊤ : Submodule ℂ A) = ⊥ :=
      P.internal.submodule_iSup_eq_top.symm.trans (iSup_eq_bot.mpr hcomponents)
    have hdim : Module.finrank ℂ A = 0 :=
      (finrank_top ℂ A).symm.trans (Submodule.finrank_eq_zero.mpr htop)
    change Module.finrank ℂ (ℂ ⊗[ℝ] (ℝ ⊗[K] H.weight.Graded m)) = 0 at hdim
    rw [Module.finrank_baseChange, Module.finrank_baseChange] at hdim
    exact hm (Module.finrank_zero_iff.mp hdim)
  · rintro ⟨p, q, rfl, h⟩ hs
    letI := hs
    exact h Module.finrank_zero_of_subsingleton

omit [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [FiniteDimensional K V] in
theorem graded_subsingleton_outside (W : IncreasingFiltration K V) (a b n : ℤ)
    (ha : W.step a=⊥) (hb : W.step b=⊤) (hn : n≤a ∨ b<n) :
    Subsingleton (W.Graded n) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply eq_top_iff.mpr
  intro x _
  change (x : V)∈W.step (n-1)
  cases hn with
  | inl h =>
    have hx : (x : V)∈(⊥ : Submodule K V) := by
      rw [← ha]; exact W.monotone h x.property
    have hx0 : (x : V)=0 := hx
    rw [hx0]
    exact Submodule.zero_mem _
  | inr h =>
    exact W.monotone (show b≤n-1 by omega) (by rw [hb]; trivial)

theorem hodgeNumber_zero_outside (H : FieldMixedHodgeStructure K V) (a b p q : ℤ)
    (ha : H.weight.step a=⊥) (hb : H.weight.step b=⊤) (h : p+q≤a ∨ b<p+q) :
    H.hodgeNumber p q=0 := by
  letI := graded_subsingleton_outside H.weight a b (p+q) ha hb h
  change Module.finrank ℂ ((H.graded (p+q)).realHodge.component (p,q))=0
  exact Module.finrank_zero_of_subsingleton

theorem finite_hodgeNumber_support (H : FieldMixedHodgeStructure K V) :
    {i : ℤ × ℤ | H.hodgeNumber i.1 i.2≠0}.Finite := by
  classical
  obtain ⟨a,b,ha,hb⟩ := H.weight.bounded
  have hs : (⋃ n∈Set.Ioc a b,{i : ℤ × ℤ | (H.graded n).hodgeNumber i.1 i.2≠0}).Finite :=
    (Set.finite_Ioc a b).biUnion (fun n _ => (H.graded n).finite_hodgeNumber_support)
  apply hs.subset
  intro i hi
  have hn : i.1+i.2∈Set.Ioc a b := by
    constructor <;> by_contra h
    · exact hi (H.hodgeNumber_zero_outside a b i.1 i.2 ha hb (Or.inl (by omega)))
    · exact hi (H.hodgeNumber_zero_outside a b i.1 i.2 ha hb (Or.inr (by omega)))
  exact Set.mem_iUnion.mpr ⟨i.1+i.2,Set.mem_iUnion.mpr ⟨hn,hi⟩⟩

def hodgeEulerPolynomial (H : FieldMixedHodgeStructure K V) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ i∈H.finite_hodgeNumber_support.toFinset,
    AddMonoidAlgebra.single i (H.hodgeNumber i.1 i.2 : ℤ)

theorem hodgeEulerPolynomial_apply (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.hodgeEulerPolynomial (p,q)=(H.hodgeNumber p q : ℤ) := by
  classical
  unfold hodgeEulerPolynomial
  change (∑ i∈H.finite_hodgeNumber_support.toFinset,
    Finsupp.single i (H.hodgeNumber i.1 i.2 : ℤ)) (p,q)=(H.hodgeNumber p q : ℤ)
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single (p,q)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hnot
    have hz : H.hodgeNumber p q=0 := by
      simpa only [Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_not] using hnot
    simp [hz]

end FieldMixedHodgeStructure
end CodexAIGC.MixedHodge
